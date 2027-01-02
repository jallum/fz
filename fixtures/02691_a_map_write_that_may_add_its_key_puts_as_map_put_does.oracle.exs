defmodule Pt do
  defstruct [:x, :y]
end

defmodule Main do
  def key(0), do: :a
  def key(_), do: "b"

  def entries(map), do: Enum.sort(Map.to_list(map))

  def main() do
    n = length(System.argv())
    IO.inspect(Map.put(%{a: 1}, :a, 2))
    IO.inspect(entries(Map.put(%{a: 1}, :b, 2)))
    IO.inspect(Map.put(%Pt{x: 1, y: 2}, :x, 5))
    IO.inspect(entries(Map.put(%Pt{x: 1, y: 2}, :z, 3)))
    IO.inspect(Map.put(%{}, key(n), n))
    IO.inspect(entries(Map.put(Map.put(%{a: 1}, :b, 2), :a, 3)))
    IO.inspect(:maps.put(:k, 1, %{}))
    try do
      Map.put(n, :a, 1)
    rescue
      error in BadMapError -> IO.inspect(error.term)
    end
  end
end

Main.main()
