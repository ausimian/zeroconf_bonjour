defmodule Zeroconf.Bonjour.Transport do
  @moduledoc """
  Behaviour seam for `mDNSResponder` Unix domain socket I/O injected into
  Layer 2 (`Zeroconf.Bonjour.Server`).

  Supports both the long-lived multiplexed UDS connection (via non-blocking
  `c:recv_async/1` + `c:handle_msg/2`) and synchronous one-shot sockets (via
  `c:recv/3`, used by `reconfirm_record_request` to read its 4-byte `mStatus`
  acknowledgement).
  """

  # Covers only the `Zeroconf.Bonjour.Transport` behaviour seam. Concrete
  # Layer 3 adapters (`Zeroconf.Bonjour.Transport.Socket`) declare their own
  # `top_level?: true` boundary so they remain outside this lower behaviour
  # boundary.
  use Zeroconf.Bonjour.Boundary,
    top_level?: true,
    deps: [Zeroconf.Bonjour.Wire, Zeroconf.Bonjour.Machine],
    exports: []

  @typedoc "Opaque transport socket handle."
  @type socket :: term()

  @typedoc "Opaque select reference returned when `c:recv_async/1` would block."
  @type select_ref :: term()

  @typedoc "Result of a non-blocking `c:recv_async/1` read."
  @type recv_async_result ::
          {:ok, binary()}
          | {:select, select_ref()}
          | {:error, term()}

  @typedoc "Classified asynchronous transport notification returned by `c:handle_msg/2`."
  @type msg_event ::
          {:data, binary()}
          | {:select_ready, select_ref()}
          | :closed
          | {:error, term()}
          | :ignore

  @doc """
  Opens and connects a Unix domain stream socket to `mDNSResponder`.
  """
  @callback connect(opts :: keyword()) :: {:ok, socket()} | {:error, term()}

  @doc """
  Writes the complete binary `data` to `socket`.
  """
  @callback send(socket(), data :: binary()) :: :ok | {:error, term()}

  @doc """
  Synchronously reads up to `length` bytes (or any available bytes when
  `length == 0`) from `socket`, waiting up to `timeout` milliseconds.
  """
  @callback recv(socket(), length :: non_neg_integer(), timeout :: timeout()) ::
              {:ok, binary()} | {:error, term()}

  @doc """
  Performs a non-blocking read on `socket`.

  Returns `{:ok, chunk}` when bytes are immediately available,
  `{:select, select_ref}` when the caller should wait for a readiness message
  classified by `c:handle_msg/2`, or `{:error, reason}` (including
  `{:error, :closed}` on daemon EOF).
  """
  @callback recv_async(socket()) :: recv_async_result()

  @doc """
  Classifies an incoming process message belonging to `socket`.
  """
  @callback handle_msg(msg :: term(), socket()) :: msg_event()

  @doc """
  Closes `socket` idempotently.
  """
  @callback close(socket()) :: :ok
end
