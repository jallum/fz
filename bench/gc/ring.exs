defmodule Ring do
  def relay(next) do
    receive do
      0 ->
        send(next, 0)

      t ->
        send(next, t - 1)
        relay(next)
    end
  end

  def build(next, 0), do: next
  def build(next, k), do: build(spawn(fn -> relay(next) end), k - 1)

  def pump(first) do
    receive do
      0 ->
        :ok

      t ->
        send(first, t - 1)
        pump(first)
    end
  end

  def main do
    first = build(self(), 15)
    send(first, 300_000)
    pump(first)
  end
end

IO.inspect(Ring.main())
