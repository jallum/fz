# map_size of a map made in the same function, from literal keys and run-time values
# target: map_size_const
defmodule Main do
  def loop(0, s), do: s
  def loop(n, s) do
    loop(n - 1, s + map_size(%{a: n, b: n + 1, c: n + 2}))
  end

  def main() do
    n = String.to_integer(hd(System.argv()))
    IO.inspect(loop(n, 0))
  end
end

Main.main()
