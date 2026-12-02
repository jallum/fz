defmodule Survive do
  def batch(0, _base, _pad, acc), do: acc
  def batch(n, base, pad, acc), do: batch(n - 1, base, pad, [<<base + n::64, pad::binary>> | acc])

  def total([], sum), do: sum
  def total([b | rest], sum), do: total(rest, sum + byte_size(b))

  def rounds(0, _pad, sum), do: sum

  def rounds(r, pad, sum) do
    live = batch(10_000, r * 10_000, pad, [])
    rounds(r - 1, pad, sum + total(live, 0))
  end

  def main do
    keep = Enum.to_list(1..200_000)
    pad = :binary.copy("x", 1016)
    {rounds(20, pad, 0), length(keep)}
  end
end

IO.inspect(Survive.main())
