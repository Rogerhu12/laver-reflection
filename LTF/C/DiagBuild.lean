import LTF.C.DiagSyntax
namespace LTF.C.Hilbert.C2.DiagSyntax
open Formula EntryCanon
open Geometry (Rule)
open LimitCodes (atomic no arrow every)
open DiagCodes (equal)
set_option maxRecDepth 8192

private theorem fresh {n : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs n) = true) : Fresh n Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

private def make60 : Tree (ex 60 raw60) := by
  let t := Tree.generalize 31 (Tree.generalize 32 (DiagCodes.eqExists))
  have h : Seq [] (ex 33 (equal 20 20 33)) := ((Seq.mp.liftTree t).inst 20 (by decide +kernel)).inst 20 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 60 raw60) (by decide +kernel)).proof

private def make61 : Tree (ex 61 raw61) := by
  let t := Tree.generalize 31 (SyntaxTags.negExists)
  have h : Seq [] (ex 32 (no 60 32)) := (Seq.mp.liftTree t).inst 60 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 61 raw61) (by decide +kernel)).proof

private def make62 : Tree (ex 62 raw62) := by
  let t := Tree.generalize 31 (Tree.generalize 32 (LimitCodes.atom))
  have h : Seq [] (ex 33 (atomic 20 23 33)) := ((Seq.mp.liftTree t).inst 20 (by decide +kernel)).inst 23 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 62 raw62) (by decide +kernel)).proof

private def make63 : Tree (ex 63 raw63) := by
  let t := Tree.generalize 31 (Tree.generalize 32 (Connective.impExists))
  have h : Seq [] (ex 33 (arrow 62 61 33)) := ((Seq.mp.liftTree t).inst 62 (by decide +kernel)).inst 61 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 63 raw63) (by decide +kernel)).proof

private def make64 : Tree (ex 64 raw64) := by
  let t := Tree.generalize 30 (Tree.generalize 32 (SyntaxTags.allExists))
  have h : Seq [] (ex 33 (every 20 63 33)) := ((Seq.mp.liftTree t).inst 20 (by decide +kernel)).inst 63 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 64 raw64) (by decide +kernel)).proof

private def make65 : Tree (ex 65 raw65) := by
  let t := Tree.generalize 31 (SyntaxTags.negExists)
  have h : Seq [] (ex 32 (no 64 32)) := (Seq.mp.liftTree t).inst 64 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 65 raw65) (by decide +kernel)).proof

private def make66 : Tree (ex 66 raw66) := by
  let t := Tree.generalize 31 (Tree.generalize 32 (LimitCodes.atom))
  have h : Seq [] (ex 33 (atomic 21 20 33)) := ((Seq.mp.liftTree t).inst 21 (by decide +kernel)).inst 20 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 66 raw66) (by decide +kernel)).proof

private def make67 : Tree (ex 67 raw67) := by
  let t := Tree.generalize 31 (Tree.generalize 32 (DiagCodes.eqExists))
  have h : Seq [] (ex 33 (equal 23 21 33)) := ((Seq.mp.liftTree t).inst 23 (by decide +kernel)).inst 21 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 67 raw67) (by decide +kernel)).proof

private def make68 : Tree (ex 68 raw68) := by
  let t := Tree.generalize 31 (Tree.generalize 32 (LimitCodes.atom))
  have h : Seq [] (ex 33 (atomic 23 20 33)) := ((Seq.mp.liftTree t).inst 23 (by decide +kernel)).inst 20 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 68 raw68) (by decide +kernel)).proof

private def make69 : Tree (ex 69 raw69) := by
  let t := Tree.generalize 31 (Tree.generalize 32 (Connective.impExists))
  have h : Seq [] (ex 33 (arrow 68 67 33)) := ((Seq.mp.liftTree t).inst 68 (by decide +kernel)).inst 67 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 69 raw69) (by decide +kernel)).proof

private def make70 : Tree (ex 70 raw70) := by
  let t := Tree.generalize 30 (Tree.generalize 32 (SyntaxTags.allExists))
  have h : Seq [] (ex 33 (every 23 69 33)) := ((Seq.mp.liftTree t).inst 23 (by decide +kernel)).inst 69 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 70 raw70) (by decide +kernel)).proof

private def make71 : Tree (ex 71 raw71) := by
  let t := Tree.generalize 31 (SyntaxTags.negExists)
  have h : Seq [] (ex 32 (no 70 32)) := (Seq.mp.liftTree t).inst 70 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 71 raw71) (by decide +kernel)).proof

private def make72 : Tree (ex 72 raw72) := by
  let t := Tree.generalize 31 (Tree.generalize 32 (Connective.impExists))
  have h : Seq [] (ex 33 (arrow 66 71 33)) := ((Seq.mp.liftTree t).inst 66 (by decide +kernel)).inst 71 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 72 raw72) (by decide +kernel)).proof

private def make73 : Tree (ex 73 raw73) := by
  let t := Tree.generalize 31 (SyntaxTags.negExists)
  have h : Seq [] (ex 32 (no 72 32)) := (Seq.mp.liftTree t).inst 72 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 73 raw73) (by decide +kernel)).proof

private def make74 : Tree (ex 74 raw74) := by
  let t := Tree.generalize 31 (Tree.generalize 32 (Connective.impExists))
  have h : Seq [] (ex 33 (arrow 62 73 33)) := ((Seq.mp.liftTree t).inst 62 (by decide +kernel)).inst 73 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 74 raw74) (by decide +kernel)).proof

private def make75 : Tree (ex 75 raw75) := by
  let t := Tree.generalize 30 (Tree.generalize 32 (SyntaxTags.allExists))
  have h : Seq [] (ex 33 (every 20 74 33)) := ((Seq.mp.liftTree t).inst 20 (by decide +kernel)).inst 74 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 75 raw75) (by decide +kernel)).proof

private def make76 : Tree (ex 76 raw76) := by
  let t := Tree.generalize 31 (SyntaxTags.negExists)
  have h : Seq [] (ex 32 (no 75 32)) := (Seq.mp.liftTree t).inst 75 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 76 raw76) (by decide +kernel)).proof

private def make77 : Tree (ex 77 raw77) := by
  let t := Tree.generalize 31 (Tree.generalize 32 (Connective.impExists))
  have h : Seq [] (ex 33 (arrow 65 76 33)) := ((Seq.mp.liftTree t).inst 65 (by decide +kernel)).inst 76 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 77 raw77) (by decide +kernel)).proof

private def make78 : Tree (ex 78 raw78) := by
  let t := Tree.generalize 31 (SyntaxTags.negExists)
  have h : Seq [] (ex 32 (no 77 32)) := (Seq.mp.liftTree t).inst 77 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 78 raw78) (by decide +kernel)).proof

private def make79 : Tree (ex 79 raw79) := by
  let t := Tree.generalize 31 (SyntaxTags.negExists)
  have h : Seq [] (ex 32 (no 78 32)) := (Seq.mp.liftTree t).inst 78 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 79 raw79) (by decide +kernel)).proof

private def make80 : Tree (ex 80 raw80) := by
  let t := Tree.generalize 31 (Tree.generalize 32 (Connective.impExists))
  have h : Seq [] (ex 33 (arrow 68 79 33)) := ((Seq.mp.liftTree t).inst 68 (by decide +kernel)).inst 79 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 80 raw80) (by decide +kernel)).proof

private def make81 : Tree (ex 81 raw81) := by
  let t := Tree.generalize 30 (Tree.generalize 32 (SyntaxTags.allExists))
  have h : Seq [] (ex 33 (every 23 80 33)) := ((Seq.mp.liftTree t).inst 23 (by decide +kernel)).inst 80 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 81 raw81) (by decide +kernel)).proof

private def make82 : Tree (ex 82 raw82) := by
  let t := Tree.generalize 31 (SyntaxTags.negExists)
  have h : Seq [] (ex 32 (no 81 32)) := (Seq.mp.liftTree t).inst 81 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 82 raw82) (by decide +kernel)).proof

private def make83 : Tree (ex 83 raw83) := by
  let t := Tree.generalize 31 (Tree.generalize 32 (LimitCodes.atom))
  have h : Seq [] (ex 33 (atomic 20 21 33)) := ((Seq.mp.liftTree t).inst 20 (by decide +kernel)).inst 21 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 83 raw83) (by decide +kernel)).proof

private def make84 : Tree (ex 84 raw84) := by
  let t := Tree.generalize 31 (Tree.generalize 32 (Connective.impExists))
  have h : Seq [] (ex 33 (arrow 83 61 33)) := ((Seq.mp.liftTree t).inst 83 (by decide +kernel)).inst 61 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 84 raw84) (by decide +kernel)).proof

private def make85 : Tree (ex 85 raw85) := by
  let t := Tree.generalize 30 (Tree.generalize 32 (SyntaxTags.allExists))
  have h : Seq [] (ex 33 (every 20 84 33)) := ((Seq.mp.liftTree t).inst 20 (by decide +kernel)).inst 84 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 85 raw85) (by decide +kernel)).proof

private def make86 : Tree (ex 86 raw86) := by
  let t := Tree.generalize 31 (SyntaxTags.negExists)
  have h : Seq [] (ex 32 (no 85 32)) := (Seq.mp.liftTree t).inst 85 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 86 raw86) (by decide +kernel)).proof

private def make87 : Tree (ex 87 raw87) := by
  let t := Tree.generalize 31 (Tree.generalize 32 (DiagCodes.eqExists))
  have h : Seq [] (ex 33 (equal 21 23 33)) := ((Seq.mp.liftTree t).inst 21 (by decide +kernel)).inst 23 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 87 raw87) (by decide +kernel)).proof

private def make88 : Tree (ex 88 raw88) := by
  let t := Tree.generalize 31 (Tree.generalize 32 (Connective.impExists))
  have h : Seq [] (ex 33 (arrow 66 87 33)) := ((Seq.mp.liftTree t).inst 66 (by decide +kernel)).inst 87 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 88 raw88) (by decide +kernel)).proof

private def make89 : Tree (ex 89 raw89) := by
  let t := Tree.generalize 30 (Tree.generalize 32 (SyntaxTags.allExists))
  have h : Seq [] (ex 33 (every 21 88 33)) := ((Seq.mp.liftTree t).inst 21 (by decide +kernel)).inst 88 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 89 raw89) (by decide +kernel)).proof

private def make90 : Tree (ex 90 raw90) := by
  let t := Tree.generalize 31 (SyntaxTags.negExists)
  have h : Seq [] (ex 32 (no 89 32)) := (Seq.mp.liftTree t).inst 89 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 90 raw90) (by decide +kernel)).proof

private def make91 : Tree (ex 91 raw91) := by
  let t := Tree.generalize 31 (Tree.generalize 32 (Connective.impExists))
  have h : Seq [] (ex 33 (arrow 68 90 33)) := ((Seq.mp.liftTree t).inst 68 (by decide +kernel)).inst 90 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 91 raw91) (by decide +kernel)).proof

private def make92 : Tree (ex 92 raw92) := by
  let t := Tree.generalize 31 (SyntaxTags.negExists)
  have h : Seq [] (ex 32 (no 91 32)) := (Seq.mp.liftTree t).inst 91 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 92 raw92) (by decide +kernel)).proof

private def make93 : Tree (ex 93 raw93) := by
  let t := Tree.generalize 31 (Tree.generalize 32 (Connective.impExists))
  have h : Seq [] (ex 33 (arrow 83 92 33)) := ((Seq.mp.liftTree t).inst 83 (by decide +kernel)).inst 92 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 93 raw93) (by decide +kernel)).proof

private def make94 : Tree (ex 94 raw94) := by
  let t := Tree.generalize 30 (Tree.generalize 32 (SyntaxTags.allExists))
  have h : Seq [] (ex 33 (every 20 93 33)) := ((Seq.mp.liftTree t).inst 20 (by decide +kernel)).inst 93 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 94 raw94) (by decide +kernel)).proof

private def make95 : Tree (ex 95 raw95) := by
  let t := Tree.generalize 31 (SyntaxTags.negExists)
  have h : Seq [] (ex 32 (no 94 32)) := (Seq.mp.liftTree t).inst 94 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 95 raw95) (by decide +kernel)).proof

private def make96 : Tree (ex 96 raw96) := by
  let t := Tree.generalize 31 (Tree.generalize 32 (Connective.impExists))
  have h : Seq [] (ex 33 (arrow 86 95 33)) := ((Seq.mp.liftTree t).inst 86 (by decide +kernel)).inst 95 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 96 raw96) (by decide +kernel)).proof

private def make97 : Tree (ex 97 raw97) := by
  let t := Tree.generalize 31 (SyntaxTags.negExists)
  have h : Seq [] (ex 32 (no 96 32)) := (Seq.mp.liftTree t).inst 96 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 97 raw97) (by decide +kernel)).proof

private def make98 : Tree (ex 98 raw98) := by
  let t := Tree.generalize 31 (SyntaxTags.negExists)
  have h : Seq [] (ex 32 (no 97 32)) := (Seq.mp.liftTree t).inst 97 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 98 raw98) (by decide +kernel)).proof

private def make99 : Tree (ex 99 raw99) := by
  let t := Tree.generalize 31 (Tree.generalize 32 (Connective.impExists))
  have h : Seq [] (ex 33 (arrow 66 98 33)) := ((Seq.mp.liftTree t).inst 66 (by decide +kernel)).inst 98 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 99 raw99) (by decide +kernel)).proof

private def make100 : Tree (ex 100 raw100) := by
  let t := Tree.generalize 30 (Tree.generalize 32 (SyntaxTags.allExists))
  have h : Seq [] (ex 33 (every 21 99 33)) := ((Seq.mp.liftTree t).inst 21 (by decide +kernel)).inst 99 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 100 raw100) (by decide +kernel)).proof

private def make101 : Tree (ex 101 raw101) := by
  let t := Tree.generalize 31 (SyntaxTags.negExists)
  have h : Seq [] (ex 32 (no 100 32)) := (Seq.mp.liftTree t).inst 100 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 101 raw101) (by decide +kernel)).proof

private def make102 : Tree (ex 102 raw102) := by
  let t := Tree.generalize 31 (SyntaxTags.negExists)
  have h : Seq [] (ex 32 (no 101 32)) := (Seq.mp.liftTree t).inst 101 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 102 raw102) (by decide +kernel)).proof

private def make103 : Tree (ex 103 raw103) := by
  let t := Tree.generalize 31 (Tree.generalize 32 (LimitCodes.atom))
  have h : Seq [] (ex 33 (atomic 23 21 33)) := ((Seq.mp.liftTree t).inst 23 (by decide +kernel)).inst 21 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 103 raw103) (by decide +kernel)).proof

private def make104 : Tree (ex 104 raw104) := by
  let t := Tree.generalize 31 (Tree.generalize 32 (Connective.impExists))
  have h : Seq [] (ex 33 (arrow 103 102 33)) := ((Seq.mp.liftTree t).inst 103 (by decide +kernel)).inst 102 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 104 raw104) (by decide +kernel)).proof

private def make105 : Tree (ex 105 raw105) := by
  let t := Tree.generalize 30 (Tree.generalize 32 (SyntaxTags.allExists))
  have h : Seq [] (ex 33 (every 23 104 33)) := ((Seq.mp.liftTree t).inst 23 (by decide +kernel)).inst 104 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 105 raw105) (by decide +kernel)).proof

private def make106 : Tree (ex 106 raw106) := by
  let t := Tree.generalize 31 (SyntaxTags.negExists)
  have h : Seq [] (ex 32 (no 105 32)) := (Seq.mp.liftTree t).inst 105 (by decide +kernel)
  exact (Alpha.convert h (q:=ex 106 raw106) (by decide +kernel)).proof

private def ctx := [raw106,raw105,raw104,raw103,raw102,raw101,raw100,raw99,raw98,raw97,raw96,raw95,raw94,raw93,raw92,raw91,raw90,raw89,raw88,raw87,raw86,raw85,raw84,raw83,raw82,raw81,raw80,raw79,raw78,raw77,raw76,raw75,raw74,raw73,raw72,raw71,raw70,raw69,raw68,raw67,raw66,raw65,raw64,raw63,raw62,raw61,raw60]
private def allSet : Seq ctx (Height.block names codes) := by
  have h : Seq ctx codes := (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak.weak (Seq.pair Seq.top.weak.weak.weak (Seq.pair Seq.top.weak.weak (Seq.pair Seq.top.weak Seq.top))))))))))))))))))))))))))))))))))))))))))))))
  exact (Seq.witness 60 (Seq.witness 61 (Seq.witness 62 (Seq.witness 63 (Seq.witness 64 (Seq.witness 65 (Seq.witness 66 (Seq.witness 67 (Seq.witness 68 (Seq.witness 69 (Seq.witness 70 (Seq.witness 71 (Seq.witness 72 (Seq.witness 73 (Seq.witness 74 (Seq.witness 75 (Seq.witness 76 (Seq.witness 77 (Seq.witness 78 (Seq.witness 79 (Seq.witness 80 (Seq.witness 81 (Seq.witness 82 (Seq.witness 83 (Seq.witness 84 (Seq.witness 85 (Seq.witness 86 (Seq.witness 87 (Seq.witness 88 (Seq.witness 89 (Seq.witness 90 (Seq.witness 91 (Seq.witness 92 (Seq.witness 93 (Seq.witness 94 (Seq.witness 95 (Seq.witness 96 (Seq.witness 97 (Seq.witness 98 (Seq.witness 99 (Seq.witness 100 (Seq.witness 101 (Seq.witness 102 (Seq.witness 103 (Seq.witness 104 (Seq.witness 105 (Seq.witness 106 h)))))))))))))))))))))))))))))))))))))))))))))))

def create : Tree (Height.block names codes) := by
  have d : Seq [] (Height.block names codes) := by
    apply Seq.obtainEx (Seq.mp.liftTree make60) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make61) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make62) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make63) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make64) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make65) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make66) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make67) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make68) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make69) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make70) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make71) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make72) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make73) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make74) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make75) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make76) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make77) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make78) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make79) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make80) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make81) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make82) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make83) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make84) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make85) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make86) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make87) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make88) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make89) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make90) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make91) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make92) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make93) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make94) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make95) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make96) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make97) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make98) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make99) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make100) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make101) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make102) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make103) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make104) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make105) _ (fresh (by decide +kernel)) (by decide +kernel)
    apply Seq.obtainEx (Seq.mp.liftTree make106) _ (fresh (by decide +kernel)) (by decide +kernel)
    exact allSet
  exact d.proof

#print axioms create
end LTF.C.Hilbert.C2.DiagSyntax
