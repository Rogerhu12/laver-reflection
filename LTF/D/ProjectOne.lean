import LTF.D.Residue

/-! Projection of the first column between two valid table codes.
Both moduli are explicit. A wrap in the larger table forces a wrap in
the smaller table by uniqueness of the remainder of the large modulus. -/
namespace LTF.D.Internal.Step

open Laver.Arith
open Laver.Arith.Term (num var)

variable {n : Nat} {Γ : Context n} {d D M N a A u U : Term n}

theorem ordinaryEq (h : Proof Γ (valid d M)) (ha : Proof Γ (.lt a d))
    (k : Proof Γ (C d M a (num 1) u)) (lt : Proof Γ (.lt (Laver.Arith.next a) d)) :
    Proof Γ (.eq (Laver.Arith.next a) u) :=
  ((entryProof d M a (num 1) (Laver.Arith.next a) u).closed.mp
    ((firstAt d M a h ha).fst.mp lt)).mp k

theorem wrappingEq (h : Proof Γ (valid d M)) (ha : Proof Γ (.lt a d))
    (k : Proof Γ (C d M a (num 1) u)) (ne : Proof Γ (.neg (.lt (Laver.Arith.next a) d))) :
    Proof Γ (.eq (num 0) u) := by
  have e := antisymmGap (Laver.Arith.next a) d ne (noReverseSucc ha)
  exact ((entryProof d M a (num 1) (num 0) u).closed.mp ((firstAt d M a h ha).snd.mp e)).mp k

theorem firstResidue (h : Proof Γ (valid d M)) (ha : Proof Γ (.lt a d))
    (k : Proof Γ (C d M a (num 1) u)) (r : Proof Γ (residue d A a)) :
    Proof Γ (residue d (Laver.Arith.next A) u) := by
  let b := Form.lt (Laver.Arith.next a) d
  have t := successorResidue r
  apply byCases b (.neg b) _ (.intro (.here _ _))
  · have e := ordinaryEq (h.more b) (ha.more b) (k.more b) (.here _ _)
    exact .intro (smallCongr (t.more b) e)
  · have ne := Proof.here (.neg b) Γ
    have e := antisymmGap (Laver.Arith.next a) d ne ((noReverseSucc ha).more _)
    have z := wrappedResidue (smallCongr (t.more _) e)
    exact .intro (smallCongr z (wrappingEq (h.more _) (ha.more _) (k.more _) ne))

theorem projectOne (h : Proof Γ (valid d M)) (H : Proof Γ (valid D N))
    (hd : Proof Γ (.lt (num 1) d)) (dvd : Proof Γ (dividesF d D))
    (ha : Proof Γ (.lt a d)) (hA : Proof Γ (.lt A D)) (hu : Proof Γ (.lt u d))
    (k : Proof Γ (C d M a (num 1) u)) (K : Proof Γ (C D N A (num 1) U))
    (r : Proof Γ (residue d A a)) : Proof Γ (residue d U u) := by
  let b := Form.lt (Laver.Arith.next A) D
  have t := firstResidue h ha k r
  apply byCases b (.neg b) _ (.intro (.here _ _))
  · have e := ordinaryEq (H.more b) (hA.more b) (K.more b) (.here _ _)
    exact .intro (largeCongr (t.more b) e)
  · have ne := Proof.here (.neg b) Γ
    have e := antisymmGap (Laver.Arith.next A) D ne ((noReverseSucc hA).more _)
    have z := largeCongr (t.more _) e
    have eu := residueUnique ((zeroInside hd).more _) (hu.more _) ((residueOfDvd dvd).more _) z
    have eU := wrappingEq (H.more _) (hA.more _) (K.more _) ne
    exact .intro (smallCongr (largeCongr (sameResidue d (num 0)) eU) eu)

def firstProjection (d D M N a A u U : Term n) : Form n :=
  .imp (valid d M) (.imp (valid D N) (.imp (.lt (num 1) d) (.imp (dividesF d D)
    (.imp (.lt a d) (.imp (.lt A D) (.imp (.lt u d)
      (.imp (C d M a (num 1) u) (.imp (C D N A (num 1) U)
        (.imp (residue d A a) (residue d U u))))))))))

theorem projectOpen (d D M N a A u U : Term n) :
    Proof [] (firstProjection d D M N a A u U) := by
  let f := valid d M
  let g := valid D N
  let s := Form.lt (num 1) d
  let t := dividesF d D
  let l := Form.lt a d
  let r := Form.lt A D
  let b := Form.lt u d
  let c := C d M a (num 1) u
  let e := C D N A (num 1) U
  let p := residue d A a
  let Δ := [p,e,c,b,r,l,t,s,g,f]
  have j : Proof Δ (residue d U u) :=
    projectOne (M := M) (N := N) (D := D) (A := A) (a := a)
      ((((((((((Proof.here f []).more g).more s).more t).more l).more r).more b).more c).more e).more p)
      (((((((((Proof.here g [f]).more s).more t).more l).more r).more b).more c).more e).more p)
      ((((((((Proof.here s [g,f]).more t).more l).more r).more b).more c).more e).more p)
      (((((((Proof.here t [s,g,f]).more l).more r).more b).more c).more e).more p)
      ((((((Proof.here l [t,s,g,f]).more r).more b).more c).more e).more p)
      (((((Proof.here r [l,t,s,g,f]).more b).more c).more e).more p)
      ((((Proof.here b [r,l,t,s,g,f]).more c).more e).more p)
      (((Proof.here c [b,r,l,t,s,g,f]).more e).more p)
      ((Proof.here e [c,b,r,l,t,s,g,f]).more p)
      (Proof.here p [e,c,b,r,l,t,s,g,f])
  exact .intro (.intro (.intro (.intro (.intro (.intro (.intro (.intro (.intro (.intro j)))))))))

def firstProjectionSentence : Form 0 :=
  close (firstProjection (var 7) (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0) : Form 8)

theorem firstProjectionProof : PA firstProjectionSentence :=
  closeProof (n := 8) (projectOpen (var 7) (var 6) (var 5) (var 4) (var 3) (var 2) (var 1) (var 0))

end LTF.D.Internal.Step
