defmodule Oracle do
  defguard numeric(v) when is_integer(v) or is_float(v)
  defguard text(v) when is_binary(v)

  def kind(v) when numeric(v), do: :number
  def kind(v) when text(v), do: :text
  def kind(_), do: :other

  def kind_of_pair(a, b) when numeric(a) and text(b), do: :number_and_text
  def kind_of_pair(_, _), do: :other

  def run do
    IO.inspect([kind(1), kind(2.5), kind("x"), kind(:a), kind(nil), kind([1])])
    IO.inspect([numeric(1), numeric(2.5), numeric("x"), text("x"), text(1)])
    IO.inspect([kind_of_pair(1, "x"), kind_of_pair("x", 1), kind_of_pair(1.5, "y")])
  end
end

Oracle.run()
