defmodule Qsort do
  def lcg(x), do: rem(x * 1_103_515_245 + 12_345, 2_147_483_648)

  def gen(0, _, acc), do: acc
  def gen(n, x, acc), do: gen(n - 1, lcg(x), [x | acc])

  def append([], ys), do: ys
  def append([h | t], ys), do: [h | append(t, ys)]

  def partition(_, [], lo, hi), do: {lo, hi}
  def partition(p, [h | t], lo, hi) when h < p, do: partition(p, t, [h | lo], hi)
  def partition(p, [h | t], lo, hi), do: partition(p, t, lo, [h | hi])

  def qsort([]), do: []

  def qsort([p | rest]) do
    {lo, hi} = partition(p, rest, [], [])
    append(qsort(lo), [p | qsort(hi)])
  end

  def main, do: length(qsort(gen(85_000, 1, [])))
end

IO.inspect(Qsort.main())
