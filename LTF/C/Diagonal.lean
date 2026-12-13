import LTF.C.Right

/-! Transport the first diagonal through the segment definition of
left multiplication. Different tests may use different rank levels. -/
namespace LTF.C.Hilbert.Diagonal
open Formula
open Descent (edge)
open Right

-- For each trace the graph of its restrictions is indexed by rank stages.
def cuts := 58
def seg := ex 19 (conj (edge cuts 13 19) (edge 19 31 32))
def imageOfSeg := conj seg (edge F 32 33)
def block (r : Formula) := ex 31 (ex 32 (ex 33 r))
def every (r : Formula) := all 31 (all 32 (all 33 r))
def hit (z : Nat) := conj (mem z 31) (conj imageOfSeg (edge 33 z z))
def agreeAt (z : Nat) := iff (edge 15 z z) (block (hit z))

/-- Diagonal part of the definition by membership in the image of
some segment. Every segment only contains cells of the uncut relation. -/
def action := all 13 (all 15 (imp (edge L 13 15) (all 17 (agreeAt 17))))
def restricts := all 13 (all 31 (all 32 (imp seg
  (all 17 (conj (imp (edge 32 17 17) (edge 13 17 17))
    (imp (mem 17 31) (imp (edge 13 17 17) (edge 32 17 17))))))))

def chosen := conj (mem 14 31) (conj (mem 16 31) imageOfSeg)
def common := onImages (block chosen)

/-- The two tests of elementarity used at a *single* bounded segment. -/
def transport := all 13 (all 14 (all 16 (imp (edge F 14 16)
  (every (imp imageOfSeg (conj (imp (edge 32 14 14) (edge 33 16 16))
    (imp (earlier 32 14) (earlier 33 16))))))))

def localLaws := conj action (conj restricts (conj common transport))
def result := conj carries skips
def claim := closed (imp localLaws result)

private theorem fresh {n : Nat} {Γ : List Formula}
    (b : Γ.all (fun r => !r.occurs n) = true) : Fresh n Γ := by
  intro r hr
  simpa using List.all_eq_true.mp b r hr

private def openBlock {Γ : List Formula} {p q : Formula} (e : Seq Γ (block p))
    (h : Seq (p::Γ) q)
    (b : [31,32,33].all (fun n => (q::Γ).all (fun r => !r.occurs n)) = true) :
    Seq Γ q := by
  simp only [List.all_cons,Bool.and_eq_true] at b
  have f : Fresh 31 (q::Γ) := fresh (by simpa only [List.all_cons,Bool.and_eq_true] using b.1)
  have g : Fresh 32 (q::Γ) := fresh (by simpa only [List.all_cons,Bool.and_eq_true] using b.2.1)
  have l : Fresh 33 (q::Γ) := fresh (by simpa only [List.all_cons,Bool.and_eq_true] using b.2.2.1)
  have gl : Fresh 33 Γ := fun t ht => l t (List.mem_cons_of_mem _ ht)
  have gg : Fresh 32 Γ := fun t ht => g t (List.mem_cons_of_mem _ ht)
  let r := ex 33 p
  let s := ex 32 r
  have h₁ : Seq (r::Γ) q :=
    Seq.obtainEx Seq.top (h.intro.weak.weak.mp Seq.top)
      (gl.cons
        (by simp [r,ex,occurs])) (l _ List.mem_cons_self)
  have h₂ : Seq (s::Γ) q :=
    Seq.obtainEx Seq.top (h₁.intro.weak.weak.mp Seq.top)
      (gg.cons
        (by simp [s,ex,occurs])) (g _ List.mem_cons_self)
  exact Seq.obtainEx e h₂ (fun t ht => f t (List.mem_cons_of_mem _ ht)) (f _ List.mem_cons_self)

private def positive : Seq [localLaws] carries := by
  apply Seq.gen 13 _ (fresh (by decide))
  apply Seq.gen 14 _ (fresh (by decide))
  apply Seq.gen 15 _ (fresh (by decide))
  apply Seq.gen 16 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.intro
  let Γ := [edge 13 14 14,linked,localLaws]
  have h : Seq Γ localLaws := Seq.top.weak.weak
  have e : Seq Γ linked := Seq.top.weak
  have s := h.second.second.first.spec.spec.spec.spec.mp e
  apply openBlock s _ (by decide)
  let Δ := chosen::Γ
  have d : Seq Δ chosen := Seq.top
  have act : Seq Γ (agreeAt 16) := (h.first.spec.spec.mp e.first).inst 16 (by decide)
  have t := d.second.second
  have cut : Seq Δ (conj (imp (edge 32 14 14) (edge 13 14 14))
      (imp (mem 14 31) (imp (edge 13 14 14) (edge 32 14 14)))) :=
    (h.second.first.spec.spec.spec.weak.mp t.first).inst 14 (by decide)
  have hit₁ := (cut.second.mp d.first).mp Seq.top.weak
  have map := (h.second.second.second.spec.spec.spec.mp e.second.first).spec.spec.spec
  have hit₂ := (map.weak.mp t).first.mp hit₁
  exact act.second.weak.mp (Seq.witness 31 (Seq.witness 32
    (Seq.witness 33 (Seq.pair d.second.first (Seq.pair t hit₂)))))

private def negative : Seq [localLaws] skips := by
  apply Seq.gen 13 _ (fresh (by decide))
  apply Seq.gen 14 _ (fresh (by decide))
  apply Seq.gen 15 _ (fresh (by decide))
  apply Seq.gen 16 _ (fresh (by decide))
  apply Seq.intro
  apply Seq.intro
  apply Seq.gen 17 _ (fresh (by decide))
  apply Seq.intro
  let Γ := [mem 17 16,earlier 13 14,linked,localLaws]
  have h : Seq Γ localLaws := Seq.top.weak.weak.weak
  have e : Seq Γ linked := Seq.top.weak.weak
  have a : Seq Γ (earlier 13 14) := Seq.top.weak
  have r : Seq Γ (mem 17 16) := Seq.top
  have act := (h.first.spec.spec.mp e.first).spec
  have no : Seq Γ (all 31 (neg (ex 32 (ex 33 (hit 17))))) := by
    apply Seq.gen 31 _ (fresh (by decide))
    apply Seq.deny _ (Seq.top : Seq (ex 32 (ex 33 (hit 17))::Γ) (ex 32 (ex 33 (hit 17))))
    apply Seq.gen 32 _ (fresh (by decide))
    apply Seq.deny _ (Seq.top : Seq (ex 33 (hit 17)::ex 32 (ex 33 (hit 17))::Γ) (ex 33 (hit 17)))
    apply Seq.gen 33 _ (fresh (by decide))
    let Δ := [ex 33 (hit 17),ex 32 (ex 33 (hit 17))] ++ Γ
    have n : Seq Δ (imp (earlier 13 14) (imp seg (earlier 32 14))) := by
      have u : Seq [localLaws] localLaws := Seq.top
      let Ω := [seg,earlier 13 14,localLaws]
      have proof : Seq Ω (earlier 32 14) := by
        apply Seq.gen 17 _ (fresh (by decide))
        have w : Seq Ω (earlier 13 14) := Seq.top.weak
        have cut := (u.second.first.spec.spec.spec.weak.weak.mp (Seq.top : Seq Ω seg)).spec
        apply Seq.intro
        exact Seq.deny (cut.first.weak.weak.mp Seq.top) (w.spec.weak.mp Seq.top).weak
      exact (Seq.mp.liftTree proof.intro.intro.intro.proof).mp h.weak.weak
    have map := (h.second.second.second.spec.spec.spec.mp e.second.first).spec.spec.spec
    have t : Seq (hit 17::Δ) (hit 17) := Seq.top
    have miss := (n.weak.mp a.weak.weak.weak).mp t.second.first.first
    have avoid := (map.weak.weak.weak.mp t.second.first).second.mp miss
    exact Seq.deny t.second.second (avoid.spec.mp r.weak.weak.weak)
  exact Seq.deny no.weak (act.first.weak.mp Seq.top)

def transfer : Tree (imp localLaws result) :=
  (Seq.pair positive negative).intro.proof

def firstDiagonal : Tree claim := Tree.bindAll transfer

end LTF.C.Hilbert.Diagonal
