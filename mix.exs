defmodule ZeroconfBonjour.MixProject do
  use Mix.Project

  @version "0.1.0"
  @source_url "https://github.com/ausimian/zeroconf_bonjour"

  def project do
    [
      app: :zeroconf_bonjour,
      version: @version,
      elixir: "~> 1.18",
      elixirc_paths: elixirc_paths(Mix.env()),
      test_ignore_filters: [~r/^test\/contract\//],
      compilers: extra_compilers(Mix.env()) ++ Mix.compilers(),
      boundary: [default: [check: [aliases: true]]],
      consolidate_protocols: Mix.env() != :test,
      start_permanent: Mix.env() == :prod,
      description:
        "macOS mDNSResponder Unix domain socket backend for Zeroconf using Erlang :socket.",
      source_url: @source_url,
      homepage_url: @source_url,
      package: package(),
      docs: &docs/0,
      dialyzer: dialyzer(),
      deps: deps(),
      aliases: aliases()
    ]
  end

  def cli do
    [
      preferred_envs: [
        precommit: :test,
        "test.laws": :laws,
        "laws.ide": :laws
      ]
    ]
  end

  def application do
    [
      extra_applications: [:logger]
    ]
  end

  defp elixirc_paths(env) when env in [:test, :laws], do: ["lib", "test/support"]
  defp elixirc_paths(_), do: ["lib"]

  defp extra_compilers(env) when env in [:test, :laws], do: [:boundary]
  defp extra_compilers(_), do: []

  defp deps do
    [
      {:zeroconf, github: "ausimian/zeroconf"},
      {:lynx, "~> 0.3.0", only: :laws},
      {:boundary, "~> 0.12.0", only: [:test, :laws], runtime: false},
      {:credo, "~> 1.7", only: [:dev, :test], runtime: false},
      {:dialyxir, "~> 1.4", only: [:dev, :test], runtime: false},
      {:ex_doc, ">= 0.0.0", only: :dev, runtime: false},
      {:publisho, "~> 1.0", only: :dev, runtime: false}
    ]
  end

  defp aliases do
    [
      precommit: [
        "compile --warnings-as-errors",
        "format --check-formatted",
        "credo --strict",
        "test"
      ],
      "test.laws": [&run_laws/1],
      "laws.ide": [&laws_ide/1]
    ]
  end

  defp package do
    [
      licenses: ["MIT"],
      links: %{"GitHub" => @source_url},
      # Explicitly list published files so any test-only C wire harness under
      # `test/c_verify/` is never bundled into Hex packages.
      files: ~w(lib .formatter.exs mix.exs README.md LYNX_PROOF_PLAN.md LICENSE.md)
    ]
  end

  defp docs do
    [
      main: "readme",
      extras: ["README.md", "LYNX_PROOF_PLAN.md", "LICENSE.md"],
      source_ref: source_ref(),
      source_url: @source_url,
      groups_for_modules: [
        "Public API": [
          Zeroconf.Bonjour
        ],
        Transports: [
          Zeroconf.Bonjour.Transport,
          Zeroconf.Bonjour.Transport.Socket
        ],
        Server: [
          Zeroconf.Bonjour.Server
        ],
        "State Machines": [
          Zeroconf.Bonjour.Machine,
          Zeroconf.Bonjour.Machine.Mux
        ],
        "Wire Framing": [
          Zeroconf.Bonjour.Wire,
          Zeroconf.Bonjour.Wire.Header,
          Zeroconf.Bonjour.Wire.Frame,
          Zeroconf.Bonjour.Wire.Deframer
        ]
      ]
    ]
  end

  # Hex tarballs omit `.git`, so they resolve to `@version`. Local
  # `mix hex.publish` builds docs inside the checkout, so tag HEAD with the
  # bare `@version` before publishing to pin HexDocs to the release tag.
  defp source_ref do
    if File.exists?(Path.join(__DIR__, ".git")) do
      git_source_ref()
    else
      @version
    end
  end

  defp git_source_ref do
    with git when is_binary(git) <- System.find_executable("git"),
         {output, 0} <-
           System.cmd(git, ["tag", "--points-at", "HEAD", "--list", @version],
             cd: __DIR__,
             stderr_to_stdout: true
           ) do
      if @version in String.split(output, ~r/\R/, trim: true), do: @version, else: "main"
    else
      nil ->
        "main"

      {output, status} ->
        detail = String.trim(output)

        Mix.shell().error(
          "Could not inspect Git tags (exit #{status}); using source_ref \"main\"." <>
            if(detail == "", do: "", else: " #{detail}")
        )

        "main"
    end
  end

  defp dialyzer do
    [
      plt_local_path: "priv/plts",
      plt_core_path: "priv/plts",
      plt_add_apps: [:mix]
    ]
  end

  defp run_laws(args) do
    {opts, paths} =
      OptionParser.parse!(args, strict: [trace: :boolean, seed: :integer, slowest: :integer])

    Mix.Task.run("app.start")
    Application.ensure_all_started(:ex_unit)
    Code.require_file("laws/test_helper.exs")

    if opts != [] do
      ExUnit.configure(opts)
    end

    files =
      case paths do
        [] -> Path.wildcard("laws/*_laws_test.exs") |> Enum.sort()
        paths -> paths
      end

    Enum.each(files, &Code.require_file/1)

    case ExUnit.run() do
      %{failures: 0} -> :ok
      %{failures: n} -> Mix.raise("#{n} Lynx law suite(s) failed")
    end
  end

  defp laws_ide(_args) do
    {_, 0} =
      System.cmd("mix", ["test.laws"],
        env: [{"MIX_ENV", "laws"}, {"LYNX_DEBUG", "olean"}],
        into: IO.stream(:stdio, :line)
      )

    for lakefile <- Path.wildcard("laws/postlude/*/lakefile.toml") |> Enum.sort() do
      path = Path.dirname(lakefile)
      IO.puts("Building Lake package #{path}...")
      {_, 0} = System.cmd("lake", ["build"], cd: path, into: IO.stream(:stdio, :line))
    end
  end
end
