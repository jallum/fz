defmodule P do
  def build(n), do: [n, :a, n * 2.5, "b", n + 2]

  def score(head, {sum, others}) when is_number(head), do: {sum + head, others}
  def score(_head, {sum, others}), do: {sum, others + 1}

  def tally([], acc), do: acc
  def tally([head | rest], acc), do: tally(rest, score(head, acc))

  def repeat(0, _list, acc), do: acc
  def repeat(times, list, acc), do: repeat(times - 1, list, tally(list, acc))
end

list = P.build(length(System.argv()) + 1)
IO.inspect(P.tally(list, {0, 0}))

total = P.repeat(1000, list, {0, 0})
IO.inspect(total)
