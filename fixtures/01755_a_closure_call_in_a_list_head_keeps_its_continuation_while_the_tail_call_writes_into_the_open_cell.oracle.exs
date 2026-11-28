defmodule P do
  def map([], _f), do: []
  def map([h | t], f), do: [f.(h) | map(t, f)]

  def sum([], acc), do: acc
  def sum([h | t], acc), do: sum(t, acc + h)
end

step = fn x -> x * 2 end
IO.inspect({length(P.map(Enum.to_list(1..1000), step)), P.sum(P.map(Enum.to_list(1..1000), step), 0)})
IO.inspect({length(P.map(Enum.to_list(1..100_000), step)), P.sum(P.map(Enum.to_list(1..100_000), step), 0)})
