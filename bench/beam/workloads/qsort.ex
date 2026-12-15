defmodule Qsort do
  def partition(_, [], lo, hi), do: {lo, hi}
  def partition(p, [h | t], lo, hi) when h < p, do: partition(p, t, [h | lo], hi)
  def partition(p, [h | t], lo, hi), do: partition(p, t, lo, [h | hi])

  def qsort(list), do: qsort(list, [])

  def qsort([], acc), do: acc
  def qsort([p | rest], acc) do
    {lo, hi} = partition(p, rest, [], [])
    qsort(lo, [p | qsort(hi, acc)])
  end

  def gen(0, _x, acc), do: acc
  def gen(n, x, acc) do
    y = rem(x * 1103515245 + 12345, 2147483648)
    gen(n - 1, y, [rem(y, 1000000) | acc])
  end

  def sum([], acc), do: acc
  def sum([h | t], acc), do: sum(t, acc + h)

  def rounds(0, _l, acc), do: acc
  def rounds(n, l, acc), do: rounds(n - 1, l, acc + sum(qsort(l), 0))

  def main do
    [n] = System.argv()
    IO.puts(rounds(String.to_integer(n) * 2, gen(200_000, 42, []), 0))
  end
end
