defmodule Spin do
  def spin(0, acc), do: acc
  def spin(n, acc), do: spin(n - 1, acc + n)

  def main do
    [n] = System.argv()
    IO.puts(spin(String.to_integer(n) * 20_000_000, 0))
  end
end
