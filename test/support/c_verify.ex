defmodule Zeroconf.Bonjour.Test.CVerify do
  @moduledoc """
  Test-only wrapper around the C wire-format verification harness
  (`test/c_verify/verify_wire.c`) compiled against Apple's open-source
  `dnssd_ipc.h` / `dnssd_ipc.c` / `dns_sd.h`.

  Compiles the verification binary lazily into `_build/test/c_verify/` and
  refuses to run outside `Mix.env() == :test`.
  """

  @c_verify_dir Path.expand("../c_verify", __DIR__)
  @vendor_dir Path.join(@c_verify_dir, "vendor")
  @sources [
    Path.join(@c_verify_dir, "verify_wire.c"),
    Path.join(@vendor_dir, "dnssd_ipc.c")
  ]
  @headers [
    Path.join(@vendor_dir, "dnssd_ipc.h"),
    Path.join(@vendor_dir, "dns_sd.h"),
    Path.join(@vendor_dir, "general.h"),
    Path.join(@vendor_dir, "mdns_strict.h")
  ]

  @doc """
  Compiles the C verification harness into `_build/test/c_verify/verify_wire`
  when needed and returns its executable path.
  """
  @spec binary_path() :: String.t()
  def binary_path do
    unless Mix.env() == :test do
      raise "CVerify is test-only and must not run in Mix.env() == #{inspect(Mix.env())}"
    end

    out_dir = Path.join(Mix.Project.build_path(), "c_verify")
    bin_path = Path.join(out_dir, "verify_wire")

    if needs_rebuild?(bin_path) do
      File.mkdir_p!(out_dir)
      compile!(bin_path)
    end

    bin_path
  end

  @doc """
  Runs the C ABI verification check (`sizeof`, `offsetof`, op codes, flags,
  and error codes) against Apple's `dnssd_ipc.h` and `dns_sd.h`.
  """
  @spec abi_check!() :: :ok
  def abi_check! do
    case System.cmd(binary_path(), ["abi"], stderr_to_stdout: true) do
      {"ABI_OK\n", 0} -> :ok
      {output, status} -> raise "C ABI check failed (exit #{status}): #{output}"
    end
  end

  @doc """
  Decodes an Elixir-encoded wire packet using Apple's C `ConvertHeaderBytes`
  and `dnssd_ipc.c` decoders, returning a map of parsed fields.
  """
  @spec decode!(binary(), keyword()) :: map()
  def decode!(packet, opts \\ []) when is_binary(packet) do
    hex = Base.encode16(packet, case: :lower)

    args =
      ["decode", hex] ++ if(Keyword.get(opts, :ctrl_path, false), do: ["--ctrl-path"], else: [])

    case System.cmd(binary_path(), args, stderr_to_stdout: true) do
      {output, 0} ->
        parse_kv_output(output)

      {output, status} ->
        raise "C wire decode failed (exit #{status}): #{output}"
    end
  end

  @doc """
  Emits a genuine Apple-encoded wire sample built by `verify_wire.c` using
  `dnssd_ipc.c` (`ConvertHeaderBytes`, `put_*`, `put_tlv_*`).
  """
  @spec emit_sample!(String.t()) :: binary()
  def emit_sample!(sample_name) when is_binary(sample_name) do
    case System.cmd(binary_path(), ["emit-sample", sample_name], stderr_to_stdout: true) do
      {output, 0} ->
        output |> String.trim() |> Base.decode16!(case: :mixed)

      {output, status} ->
        raise "C emit-sample #{sample_name} failed (exit #{status}): #{output}"
    end
  end

  defp needs_rebuild?(bin_path) do
    case File.stat(bin_path, time: :posix) do
      {:ok, %{mtime: bin_mtime}} ->
        Enum.any?(@sources ++ @headers, fn path ->
          File.stat!(path, time: :posix).mtime > bin_mtime
        end)

      {:error, _} ->
        true
    end
  end

  defp compile!(bin_path) do
    cc = System.get_env("CC") || System.find_executable("cc") || raise("No C compiler found")
    tmp_path = "#{bin_path}.tmp.#{System.unique_integer([:positive])}"

    args =
      [
        "-std=c11",
        "-D_POSIX_C_SOURCE=200809L",
        "-Wall",
        "-Wextra",
        "-Werror",
        "-I#{@vendor_dir}"
      ] ++ @sources ++ ["-o", tmp_path]

    case System.cmd(cc, args, stderr_to_stdout: true) do
      {_output, 0} ->
        File.rename!(tmp_path, bin_path)

      {output, status} ->
        File.rm(tmp_path)
        raise "Failed to compile C wire harness (exit #{status}):\n#{output}"
    end
  end

  @hex_fields ~w(client_context ctrl_path name regtype domain host hostname fullname target txt_record rdata)

  defp parse_kv_output(output) do
    output
    |> String.split("\n", trim: true)
    |> Map.new(fn line ->
      [key, value] = String.split(line, "=", parts: 2)

      parsed =
        if key in @hex_fields do
          Base.decode16!(value, case: :mixed)
        else
          String.to_integer(value)
        end

      {key, parsed}
    end)
  end
end
