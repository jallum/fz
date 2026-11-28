defmodule P do
  def second([]), do: []
  def second([_ | t]), do: t

  def start(l), do: [0 | second(l)]

  def sum([], acc), do: acc
  def sum([h | t], acc), do: sum(t, acc + h)
end

xs = Enum.to_list(1..1000)
ys = P.start(xs)
IO.inspect({length(ys), P.sum(ys, 0)})
