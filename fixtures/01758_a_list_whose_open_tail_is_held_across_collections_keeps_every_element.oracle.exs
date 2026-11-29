defmodule P do
  def inc([]), do: []
  def inc([h | t]), do: [h + 1 | inc(t)]

  def sum([], acc), do: acc
  def sum([h | t], acc), do: sum(t, acc + h)
end

xs = Enum.to_list(1..10_000)
first = P.inc(xs)
second = P.inc(first)
third = P.inc(second)

IO.inspect({length(first), P.sum(first, 0)})
IO.inspect({length(second), P.sum(second, 0)})
IO.inspect({length(third), P.sum(third, 0)})
IO.inspect(P.sum(xs, 0))
