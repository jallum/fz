defmodule Quantum do
  def loop(0, _pad, acc), do: acc

  def loop(n, pad, acc) do
    b = <<n::64, pad::binary>>
    loop(n - 1, pad, acc + byte_size(b))
  end

  def main do
    pad = :binary.copy("x", 65_528)
    loop(20_000, pad, 0)
  end
end

IO.inspect(Quantum.main())
