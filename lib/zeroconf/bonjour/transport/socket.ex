defmodule Zeroconf.Bonjour.Transport.Socket do
  @moduledoc """
  Layer 3 `Zeroconf.Bonjour.Transport` implementation over Erlang's `:socket`
  against `/var/run/mDNSResponder` (respecting `DNSSD_UDS_PATH`).

  Pure OTP `:socket` with zero NIFs; compiles cleanly on both macOS and Linux.
  """

  @behaviour Zeroconf.Bonjour.Transport

  import Kernel, except: [send: 2]

  use Zeroconf.Bonjour.Boundary,
    top_level?: true,
    deps: [Zeroconf.Bonjour.Wire, Zeroconf.Bonjour.Transport],
    exports: []

  alias Zeroconf.Bonjour.Wire.Frame

  @default_uds_path "/var/run/mDNSResponder"
  @default_connect_timeout 5_000

  @doc """
  Resolves and validates the `mDNSResponder` Unix domain socket path from
  `opts[:path]`, `DNSSD_UDS_PATH`, or the default `"/var/run/mDNSResponder"`.

  Explicit non-`nil` invalid `:path` values (empty binaries, non-binaries, or
  binaries containing embedded NUL bytes) return `{:error, {:invalid_option, ...}}`
  instead of silently falling back to the system socket.
  """
  @spec resolve_path(keyword()) :: {:ok, String.t()} | {:error, {:invalid_option, term()}}
  def resolve_path(opts \\ []) do
    if Keyword.keyword?(opts) do
      case Keyword.fetch(opts, :path) do
        {:ok, nil} -> {:ok, env_or_default_path()}
        {:ok, path} -> validate_explicit_path(path)
        :error -> {:ok, env_or_default_path()}
      end
    else
      {:error, {:invalid_option, {:opts, opts}}}
    end
  end

  @impl Zeroconf.Bonjour.Transport
  def connect(opts \\ []) do
    with {:ok, path} <- resolve_path(opts),
         {:ok, timeout} <- parse_connect_timeout(opts),
         {:ok, sock} <- :socket.open(:local, :stream, :default) do
      connect_socket(sock, path, timeout)
    end
  end

  defp connect_socket(sock, path, timeout) do
    case :socket.connect(sock, %{family: :local, path: path}, timeout) do
      :ok ->
        {:ok, sock}

      {:error, reason} ->
        _ = :socket.close(sock)
        {:error, reason}
    end
  end

  defp validate_explicit_path(path) when is_binary(path) and byte_size(path) > 0 do
    if Frame.nul_free?(path) do
      {:ok, path}
    else
      {:error, {:invalid_option, {:path, path}}}
    end
  end

  defp validate_explicit_path(invalid) do
    {:error, {:invalid_option, {:path, invalid}}}
  end

  defp env_or_default_path do
    case System.get_env("DNSSD_UDS_PATH") do
      env_path when is_binary(env_path) and byte_size(env_path) > 0 ->
        if Frame.nul_free?(env_path), do: env_path, else: @default_uds_path

      _unset ->
        @default_uds_path
    end
  end

  defp parse_connect_timeout(opts) do
    case Keyword.get(opts, :connect_timeout, @default_connect_timeout) do
      :infinity -> {:ok, :infinity}
      ms when is_integer(ms) and ms >= 0 -> {:ok, ms}
      other -> {:error, {:invalid_option, {:connect_timeout, other}}}
    end
  end

  @impl Zeroconf.Bonjour.Transport
  def send(_sock, <<>>), do: :ok

  def send(sock, data) when is_binary(data) do
    case :socket.send(sock, data) do
      :ok -> :ok
      {:ok, rest} when is_binary(rest) -> send(sock, rest)
      {:error, {reason, _rest}} -> {:error, reason}
      {:error, reason} -> {:error, reason}
    end
  end

  @impl Zeroconf.Bonjour.Transport
  def recv(sock, length, timeout) when is_integer(length) and length >= 0 do
    sock
    |> :socket.recv(length, timeout)
    |> normalize_recv(length)
  end

  defp normalize_recv({:ok, <<>>}, _length), do: {:error, :closed}
  defp normalize_recv({:ok, data}, 0) when is_binary(data), do: {:ok, data}

  defp normalize_recv({:ok, data}, length) when is_binary(data) do
    if byte_size(data) == length, do: {:ok, data}, else: {:error, :closed}
  end

  defp normalize_recv({:error, {reason, _partial}}, _length), do: {:error, reason}
  defp normalize_recv({:error, reason}, _length), do: {:error, reason}

  @impl Zeroconf.Bonjour.Transport
  def recv_async(sock) do
    case :socket.recv(sock, 0, :nowait) do
      {:ok, <<>>} ->
        {:error, :closed}

      {:ok, data} when is_binary(data) ->
        {:ok, data}

      {:select, {:select_info, :recv, select_ref}} ->
        {:select, select_ref}

      {:select_read, {{:select_info, :recv, _select_ref}, data}} when is_binary(data) ->
        if byte_size(data) == 0, do: {:error, :closed}, else: {:ok, data}

      {:error, reason} ->
        {:error, reason}
    end
  end

  @impl Zeroconf.Bonjour.Transport
  def handle_msg({:"$socket", sock, :select, select_ref}, sock) do
    {:select_ready, select_ref}
  end

  def handle_msg({:"$socket", sock, :abort, {_select_ref, :closed}}, sock) do
    :closed
  end

  def handle_msg({:"$socket", sock, :abort, {_select_ref, reason}}, sock) do
    {:error, reason}
  end

  def handle_msg(_msg, _sock) do
    :ignore
  end

  @impl Zeroconf.Bonjour.Transport
  def close(sock) do
    _ = :socket.close(sock)
    :ok
  end
end
