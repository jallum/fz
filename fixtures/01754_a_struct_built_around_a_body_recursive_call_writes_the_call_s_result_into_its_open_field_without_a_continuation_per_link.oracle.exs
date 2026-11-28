defmodule Link do
  defstruct [:value, :next]
end

defmodule P do
  def chain(0), do: nil
  def chain(n), do: %Link{value: n, next: chain(n - 1)}

  def sum(nil, length, acc), do: {length, acc}
  def sum(%Link{value: value, next: next}, length, acc), do: sum(next, length + 1, acc + value)
end

IO.inspect(P.sum(P.chain(1000), 0, 0))
IO.inspect(P.sum(P.chain(100_000), 0, 0))
