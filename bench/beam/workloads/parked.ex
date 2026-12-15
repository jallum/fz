defmodule Parked do
  def wait do
    receive do
      _ -> nil
    end
  end

  def spawn_n(0, acc), do: acc
  def spawn_n(n, acc), do: spawn_n(n - 1, [spawn(&wait/0) | acc])

  def wake([]), do: nil
  def wake([p | ps]) do
    send(p, :go)
    wake(ps)
  end

  def pause do
    receive do
    after
      4000 -> nil
    end
  end

  def main do
    [n] = System.argv()
    ps = spawn_n(String.to_integer(n), [])
    IO.puts("parked")
    pause()
    wake(ps)
    IO.puts("done")
  end
end
