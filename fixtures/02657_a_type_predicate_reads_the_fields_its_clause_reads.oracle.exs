defmodule Point do
  defstruct [:x, :y]
end

defmodule Tests do
  defguard is_point(v) when is_struct(v, Point) and is_map_key(v, :x)
  defguard is_placed(v) when is_struct(v, Point) and is_integer(v.x) and is_integer(v.y)
  defguard is_sized(v) when is_map(v) and is_integer(v.size)

  defguard is_reply(v)
           when (is_tuple(v) and tuple_size(v) == 2 and elem(v, 0) == :error) or
                  (is_tuple(v) and tuple_size(v) == 2 and elem(v, 0) == :ok and
                     is_struct(elem(v, 1), Point) and is_atom(elem(v, 1).x))

  def kind(v) when is_placed(v), do: {:placed, v.x + v.y}
  def kind(v) when is_point(v), do: {:point, v.x}
  def kind(v) when is_sized(v), do: {:sized, v.size}
  def kind(v) when is_reply(v), do: {:reply, elem(v, 0)}
  def kind(_), do: :other

  def called(v), do: {placed?(v), point?(v), sized?(v), reply?(v)}

  defp placed?(v) when is_placed(v), do: true
  defp placed?(_), do: false
  defp point?(v) when is_point(v), do: true
  defp point?(_), do: false
  defp sized?(v) when is_sized(v), do: true
  defp sized?(_), do: false
  defp reply?(v) when is_reply(v), do: true
  defp reply?(_), do: false
end

defmodule Oracle do
  def run do
    for v <- [
          %Point{x: 1, y: 2},
          %Point{x: 1, y: :b},
          Map.delete(%Point{x: 1, y: 2}, :x),
          %{size: 3},
          %{size: :big},
          {:ok, %Point{x: :a}},
          {:ok, %Point{x: 1}},
          {:error, 1},
          {:error},
          1
        ] do
      IO.inspect({Tests.kind(v), Tests.called(v)})
    end
  end
end

Oracle.run()
