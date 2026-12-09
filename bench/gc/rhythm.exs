defmodule Rhythm do
  def build(0, acc), do: acc
  def build(n, acc), do: build(n - 1, [n | acc])

  def sum([], acc), do: acc
  def sum([h | t], acc), do: sum(t, acc + h)

  def rounds(0, _length, acc), do: acc
  def rounds(n, length, acc), do: rounds(n - 1, length, acc + sum(build(length, []), 0))

  def length_from([]), do: 100_000
  def length_from([length]), do: String.to_integer(length)

  def main, do: rounds(24, length_from(System.argv()), 0)
end

IO.inspect(Rhythm.main())
