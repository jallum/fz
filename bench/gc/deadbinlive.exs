defmodule Deadbinlive do
  def loop(0, _pad, acc), do: acc

  def loop(n, pad, acc) do
    b = <<n::64, pad::binary>>
    loop(n - 1, pad, acc + byte_size(b))
  end

  def main do
    keep = Enum.to_list(1..200_000)
    pad = :binary.copy("x", 1016)
    r = loop(100_000, pad, 0)
    {r, length(keep)}
  end
end

IO.inspect(Deadbinlive.main())
