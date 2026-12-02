defmodule MapPuts do
  def main do
    m = Enum.reduce(1..640_000, %{}, fn i, acc -> :maps.put(rem(i * 7919, 5003), i, acc) end)
    map_size(m)
  end
end

IO.inspect(MapPuts.main())
