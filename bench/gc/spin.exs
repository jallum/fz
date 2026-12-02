defmodule Spin do
  def spin(0, acc), do: acc
  def spin(n, acc), do: spin(n - 1, acc + n)

  def main, do: spin(8_500_000, 0)
end

IO.inspect(Spin.main())
