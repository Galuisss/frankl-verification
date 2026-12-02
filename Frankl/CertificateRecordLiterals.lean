module
public meta import Lean.Elab.Command
public meta import Lean.Data.RArray

public meta section
open Lean Elab Command
namespace FranklRecordLiteral

private partial def fromBytes (b : ByteArray) (atPos n : Nat) : Nat := Id.run do
  if n ≤ 8 then
    let mut v := 0
    for j in [:n] do
      v := v ||| (b[atPos+j]!.toNat <<< (8*j))
    return v
  let h := n/2
  return fromBytes b atPos h ||| (fromBytes b (atPos+h) (n-h) <<< (8*h))

/-- Load fixed-size natural records into a transparent balanced lookup tree. -/
elab "nat_records " id:ident file:str width:num : command => do
  let size := width.getNat
  let dir := System.FilePath.mk (← getFileName) |>.parent.getD "."
  let bytes ← IO.FS.readBinFile (dir / file.getString)
  if size == 0 || bytes.size % size != 0 then throwErrorAt file "invalid fixed record size"
  let mut values : Array Nat := #[]
  for i in [:bytes.size/size] do
    values := values.push (fromBytes bytes (i*size) size)
  if h : 0 < values.size then
    let value ← liftTermElabM <| RArray.toExpr (mkConst ``Nat) mkRawNatLit (RArray.ofArray values h)
    let name := (← getCurrNamespace) ++ id.getId
    liftCoreM <| addDecl <| .defnDecl {
      name, levelParams := [], type := mkApp (mkConst ``RArray [.zero]) (mkConst ``Nat),
      value, hints := .abbrev, safety := .safe
    }
  else throwErrorAt file "empty record table"

end FranklRecordLiteral
