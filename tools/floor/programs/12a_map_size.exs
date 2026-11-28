# map_size of a flat map of run-time size that is a parameter of the loop
# target: map_size
defmodule Main do
  def loop(0, _m, s), do: s
  def loop(n, m, s) do
    loop(n - 1, m, s + map_size(m))
  end

  def main() do
    n = String.to_integer(hd(System.argv()))
    m = Map.put(%{1 => 1, 2 => 2}, n, n)
    IO.inspect(loop(n, m, 0))
  end
end

Main.main()
