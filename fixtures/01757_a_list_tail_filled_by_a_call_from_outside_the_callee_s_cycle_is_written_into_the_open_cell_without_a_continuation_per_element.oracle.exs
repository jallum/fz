defmodule P do
  def inc([]), do: []
  def inc([h | t]), do: [h + 1 | inc(t)]

  def start(h, l), do: [h | inc(l)]

  def sum([], acc), do: acc
  def sum([h | t], acc), do: sum(t, acc + h)
end

xs = Enum.to_list(1..1000)
ys = P.start(0, xs)
IO.inspect({length(ys), P.sum(ys, 0)})
