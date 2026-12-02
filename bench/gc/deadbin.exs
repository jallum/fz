defmodule Deadbin do
  def loop(0, _pad, acc), do: acc

  def loop(n, pad, acc) do
    b = <<n::64, pad::binary>>
    loop(n - 1, pad, acc + byte_size(b))
  end

  def main do
    pad = :binary.copy("x", 1016)
    loop(100_000, pad, 0)
  end
end

IO.inspect(Deadbin.main())
