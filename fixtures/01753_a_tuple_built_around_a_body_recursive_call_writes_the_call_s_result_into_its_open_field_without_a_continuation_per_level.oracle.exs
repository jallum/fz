defmodule P do
  def chain(0), do: :leaf
  def chain(n), do: {n, chain(n - 1)}

  def sum(:leaf, depth, acc), do: {depth, acc}
  def sum({n, rest}, depth, acc), do: sum(rest, depth + 1, acc + n)
end

IO.inspect(P.sum(P.chain(1000), 0, 0))
IO.inspect(P.sum(P.chain(100_000), 0, 0))
