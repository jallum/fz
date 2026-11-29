defmodule P do
  def inc([]), do: []
  def inc([h | t]), do: [h + 1 | inc(t)]

  def app([], ys), do: ys
  def app([h | t], ys), do: [h | app(t, ys)]

  def sum([], acc), do: acc
  def sum([h | t], acc), do: sum(t, acc + h)
end

xs1 = Enum.to_list(1..1000)
xs2 = Enum.to_list(1..100_000)
inc1 = P.inc(xs1)
app1 = P.app(inc1, [0])
inc2 = P.inc(xs2)
app2 = P.app(inc2, [0])

IO.inspect({length(inc1), P.sum(inc1, 0)})
IO.inspect({length(app1), P.sum(app1, 0)})
IO.inspect({length(inc2), P.sum(inc2, 0)})
IO.inspect({length(app2), P.sum(app2, 0)})
