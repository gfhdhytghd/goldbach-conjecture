import Sub5535TypeI2Centered1Plus1
open AN3Sieve
def main : IO Unit := do
  let bad := Grid.blocks.flatten.filter (fun t => !t.good)
  let fineBad := Frontier.blocks.flatten.filter (fun t => !t.good)
  if !bad.isEmpty then throw <| IO.userError s!"Rejected coarse chunks {(bad.take 8).map Grid.Tile.path}"
  if !fineBad.isEmpty then throw <| IO.userError s!"Rejected fine chunks {(fineBad.take 8).map Frontier.Tile.path}"
  IO.println s!"Full interval, arc-tag and price replay passed on {Grid.blocks.flatten.length} and {Frontier.blocks.flatten.length} chunks."
