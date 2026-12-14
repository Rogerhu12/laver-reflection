import LTF.UD1.CellFrame

/-! Align every occurrence of d+1 and (d+1)^(b+d*a) in a
query with one fixed selection of the five graph values. Values can
come from different histories and different temporary scopes. -/
namespace LTF.UD1.CellMatch
open LTF.C LTF.C.Hilbert LTF.C.Hilbert.Formula
open LTF.U1 LTF.U1.Arithmetic
open GraphLink (edge)
open GraphForm (unitAt)
open CellShape (radix offset indexAt scale upperDigit upperRemainder)

private theorem fresh {i : Nat} {Γ : List Formula}
    (h : Γ.all (fun p => !p.occurs i) = true) : Fresh i Γ := by
  intro p hp
  simpa using List.all_eq_true.mp h p hp

def given := conj laws CellFrame.frame

private def unpack (x : Nat) : Rule (unitAt x) (ex 0 (conj (vacuous 0) (succAt 0 x))) := by
  let H := unitAt x
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (ex 0 (conj (vacuous 0) (succAt 0 x))) := by
    apply Seq.deny _ h.weak
    apply Seq.gen 0 _ (by simp [Fresh,H,unitAt,occurs])
    apply Seq.intro
    let Γ := [vacuous 0,all 0 (neg (conj (vacuous 0) (succAt 0 x))),H]
    have t : Seq Γ (all 0 (neg (conj (vacuous 0) (succAt 0 x)))) := Seq.top.weak
    exact Seq.deny (Seq.pair Seq.top.weak Seq.top) t.spec.weak
  exact d.intro.proof

private def oneRule : Rule (conj (unitAt 90) (unitAt 91)) (eq 90 91) := by
  let H := conj (unitAt 90) (unitAt 91)
  let x := conj (vacuous 4) (succAt 4 90)
  let y := conj (vacuous 8) (succAt 8 91)
  have h : Seq [H] H := Seq.top
  have a : Seq [H] (ex 4 x) := Alpha.convert ((Seq.mp.liftTree (unpack 90)).mp h.first) (by decide)
  have b : Seq [H] (ex 8 y) := Alpha.convert ((Seq.mp.liftTree (unpack 91)).mp h.second) (by decide)
  have d : Seq [H] (eq 90 91) := by
    apply Seq.obtainEx a _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx b.weak _ (fresh (by decide)) (by decide)
    let Γ := [y,x,H]
    have r : Seq Γ x := Seq.top.weak
    have s : Seq Γ y := Seq.top
    have e := ((Seq.mp.liftTree emptyUnique).mp s.first).mp r.first
    have p : Seq Γ (succAt 4 91) := eqMove e s.second (by decide)
    have u := Tree.generalize 8 (Tree.generalize 5 succUnique)
    have w : Seq Γ (imp (succAt 4 90) (imp (succAt 4 91) (eq 90 91))) :=
      ((Seq.mp.liftTree u).inst 90 (by decide)).inst 91 (by decide)
    exact (w.mp r.second).mp p
  exact d.intro.proof

private def base161 : Rule (conj (radix 162 161) given) (eq 161 91) := by
  let H := conj (radix 162 161) given
  let B := conj (eq 70 162) (conj (unitAt 163) (edge .plus 162 163 161))
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (eq 161 91) := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [B,ex 163 B,H]
    have v : Seq Γ B := Seq.top
    have t : Seq Γ given := h.second.weak.weak
    have u : Seq Γ (imp (conj (unitAt 90) (unitAt 163)) (eq 90 163)) :=
      (Seq.mp.liftTree (Tree.generalize 91 oneRule)).inst 163 (by decide)
    have e := u.mp (Seq.pair t.second.first.first v.second.first)
    have k := Edge.move v.second.second (Edge.flip v.first) (Edge.flip e)
      (Seq.ax (.refl 161)) (by unfold Edge.valid LinkUnique.outside; decide)
    exact Edge.unique (k := .plus) t.first.first k t.second.first.second
      (by unfold LinkUnique.external LinkUnique.outside; decide)
  exact d.intro.proof

private def base164 : Rule (conj (radix 166 164) given) (eq 164 91) := by
  let H := conj (radix 166 164) given
  let B := conj (eq 70 166) (conj (unitAt 167) (edge .plus 166 167 164))
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (eq 164 91) := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [B,ex 167 B,H]
    have v : Seq Γ B := Seq.top
    have t : Seq Γ given := h.second.weak.weak
    have u : Seq Γ (imp (conj (unitAt 90) (unitAt 167)) (eq 90 167)) :=
      (Seq.mp.liftTree (Tree.generalize 91 oneRule)).inst 167 (by decide)
    have e := u.mp (Seq.pair t.second.first.first v.second.first)
    have k := Edge.move v.second.second (Edge.flip v.first) (Edge.flip e)
      (Seq.ax (.refl 164)) (by unfold Edge.valid LinkUnique.outside; decide)
    exact Edge.unique (k := .plus) t.first.first k t.second.first.second
      (by unfold LinkUnique.external LinkUnique.outside; decide)
  exact d.intro.proof

private def base168 : Rule (conj (radix 170 168) given) (eq 168 91) := by
  let H := conj (radix 170 168) given
  let B := conj (eq 70 170) (conj (unitAt 171) (edge .plus 170 171 168))
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (eq 168 91) := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [B,ex 171 B,H]
    have v : Seq Γ B := Seq.top
    have t : Seq Γ given := h.second.weak.weak
    have u : Seq Γ (imp (conj (unitAt 90) (unitAt 171)) (eq 90 171)) :=
      (Seq.mp.liftTree (Tree.generalize 91 oneRule)).inst 171 (by decide)
    have e := u.mp (Seq.pair t.second.first.first v.second.first)
    have k := Edge.move v.second.second (Edge.flip v.first) (Edge.flip e)
      (Seq.ax (.refl 168)) (by unfold Edge.valid LinkUnique.outside; decide)
    exact Edge.unique (k := .plus) t.first.first k t.second.first.second
      (by unfold LinkUnique.external LinkUnique.outside; decide)
  exact d.intro.proof

def base170 : Rule (conj (radix 172 170) given) (eq 170 91) := by
  let H := conj (radix 172 170) given
  let B := conj (eq 70 172) (conj (unitAt 173) (edge .plus 172 173 170))
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (eq 170 91) := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [B,ex 173 B,H]
    have v : Seq Γ B := Seq.top
    have t : Seq Γ given := h.second.weak.weak
    have u : Seq Γ (imp (conj (unitAt 90) (unitAt 173)) (eq 90 173)) :=
      (Seq.mp.liftTree (Tree.generalize 91 oneRule)).inst 173 (by decide)
    have e := u.mp (Seq.pair t.second.first.first v.second.first)
    have k := Edge.move v.second.second (Edge.flip v.first) (Edge.flip e)
      (Seq.ax (.refl 170)) (by unfold Edge.valid LinkUnique.outside; decide)
    exact Edge.unique (k := .plus) t.first.first k t.second.first.second
      (by unfold LinkUnique.external LinkUnique.outside; decide)
  exact d.intro.proof

private def line167 : Rule (conj (offset 168 167) given) (eq 167 92) := by
  let H := conj (offset 168 167) given
  let B := conj (eq 70 168) (conj (eq 120 169) (edge .times 168 169 167))
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (eq 167 92) := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [B,ex 169 B,H]
    have v : Seq Γ B := Seq.top
    have t : Seq Γ given := h.second.weak.weak
    have k := Edge.move v.second.second (Edge.flip v.first) (Edge.flip v.second.first)
      (Seq.ax (.refl 167)) (by unfold Edge.valid LinkUnique.outside; decide)
    exact Edge.unique (k := .times) t.first.second.first k t.second.second.first.first
      (by unfold LinkUnique.external LinkUnique.outside; decide)
  exact d.intro.proof

private def address165 : Rule (conj (indexAt 166 165) given) (eq 165 93) := by
  let H := conj (indexAt 166 165) given
  let B := conj (eq 121 166) (conj (offset 168 167) (edge .plus 166 167 165))
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (eq 165 93) := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [B,ex 167 B,H]
    have v : Seq Γ B := Seq.top
    have t : Seq Γ given := h.second.weak.weak
    have w := (Seq.mp.liftTree line167).mp (Seq.pair v.second.first t)
    have k := Edge.move v.second.second (Edge.flip v.first) w
      (Seq.ax (.refl 165)) (by unfold Edge.valid LinkUnique.outside; decide)
    exact Edge.unique (k := .plus) t.first.first k t.second.second.first.second
      (by unfold LinkUnique.external LinkUnique.outside; decide)
  exact d.intro.proof

private def power163 : Rule (conj (scale 164 163) given) (eq 163 94) := by
  let H := conj (scale 164 163) given
  let B := conj (radix 166 164) (conj (indexAt 166 165) (edge .power 164 165 163))
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (eq 163 94) := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [B,ex 165 B,H]
    have v : Seq Γ B := Seq.top
    have t : Seq Γ given := h.second.weak.weak
    have r := (Seq.mp.liftTree base164).mp (Seq.pair v.first t)
    have w := (Seq.mp.liftTree address165).mp (Seq.pair v.second.first t)
    have k := Edge.move v.second.second r w
      (Seq.ax (.refl 163)) (by unfold Edge.valid LinkUnique.outside; decide)
    exact Edge.unique (k := .power) t.first.second.second k t.second.second.second
      (by unfold LinkUnique.external LinkUnique.outside; decide)
  exact d.intro.proof

private def line171 : Rule (conj (offset 172 171) given) (eq 171 92) := by
  let H := conj (offset 172 171) given
  let B := conj (eq 70 172) (conj (eq 120 173) (edge .times 172 173 171))
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (eq 171 92) := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [B,ex 173 B,H]
    have v : Seq Γ B := Seq.top
    have t : Seq Γ given := h.second.weak.weak
    have k := Edge.move v.second.second (Edge.flip v.first) (Edge.flip v.second.first)
      (Seq.ax (.refl 171)) (by unfold Edge.valid LinkUnique.outside; decide)
    exact Edge.unique (k := .times) t.first.second.first k t.second.second.first.first
      (by unfold LinkUnique.external LinkUnique.outside; decide)
  exact d.intro.proof

private def address169 : Rule (conj (indexAt 170 169) given) (eq 169 93) := by
  let H := conj (indexAt 170 169) given
  let B := conj (eq 121 170) (conj (offset 172 171) (edge .plus 170 171 169))
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (eq 169 93) := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [B,ex 171 B,H]
    have v : Seq Γ B := Seq.top
    have t : Seq Γ given := h.second.weak.weak
    have w := (Seq.mp.liftTree line171).mp (Seq.pair v.second.first t)
    have k := Edge.move v.second.second (Edge.flip v.first) w
      (Seq.ax (.refl 169)) (by unfold Edge.valid LinkUnique.outside; decide)
    exact Edge.unique (k := .plus) t.first.first k t.second.second.first.second
      (by unfold LinkUnique.external LinkUnique.outside; decide)
  exact d.intro.proof

def power166 : Rule (conj (scale 168 166) given) (eq 166 94) := by
  let H := conj (scale 168 166) given
  let B := conj (radix 170 168) (conj (indexAt 170 169) (edge .power 168 169 166))
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (eq 166 94) := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    let Γ := [B,ex 169 B,H]
    have v : Seq Γ B := Seq.top
    have t : Seq Γ given := h.second.weak.weak
    have r := (Seq.mp.liftTree base168).mp (Seq.pair v.first t)
    have w := (Seq.mp.liftTree address169).mp (Seq.pair v.second.first t)
    have k := Edge.move v.second.second r w
      (Seq.ax (.refl 166)) (by unfold Edge.valid LinkUnique.outside; decide)
    exact Edge.unique (k := .power) t.first.second.second k t.second.second.second
      (by unfold LinkUnique.external LinkUnique.outside; decide)
  exact d.intro.proof

def digitBound : Rule (conj upperDigit given) (mem 122 91) := by
  let H := conj upperDigit given
  let B := conj (eq 122 160) (conj (radix 162 161) (mem 160 161))
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (mem 122 91) := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have v : Seq [B,ex 161 B,H] B := Seq.top
    have p := (Seq.mp.liftTree base161).mp (Seq.pair v.second.first h.second.weak.weak)
    exact Edge.cross v.second.second (Edge.flip v.first) p (by decide) (by decide)
  exact d.intro.proof

def remainderBound : Rule (conj upperRemainder given) (mem 161 94) := by
  let H := conj upperRemainder given
  let B := conj (eq 161 162) (conj (scale 164 163) (mem 162 163))
  have h : Seq [H] H := Seq.top
  have d : Seq [H] (mem 161 94) := by
    apply Seq.obtainEx h.first _ (fresh (by decide)) (by decide)
    apply Seq.obtainEx Seq.top _ (fresh (by decide)) (by decide)
    have v : Seq [B,ex 163 B,H] B := Seq.top
    have p := (Seq.mp.liftTree power163).mp (Seq.pair v.second.first h.second.weak.weak)
    exact Edge.cross v.second.second (Edge.flip v.first) p (by decide) (by decide)
  exact d.intro.proof

#print axioms base170
#print axioms power166
#print axioms digitBound
#print axioms remainderBound

end LTF.UD1.CellMatch
