defmodule JsonDecode do
  def main do
    items =
      Enum.map_join(1..6100, ",", fn i ->
        "{\"id\":" <> Integer.to_string(i) <> ",\"name\":\"item\",\"tags\":[1,2,3]}"
      end)

    {:ok, v} = JSON.decode("[" <> items <> "]")
    length(v)
  end
end

IO.inspect(JsonDecode.main())
