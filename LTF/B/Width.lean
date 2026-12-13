import LTF.B.Numeric

/-!
# Arithmetic splicing of checked tapes

A record carries the tape code, its binary place multiplier, the number
of lines and the conclusion. With all four fields already present, each
proof instruction below is a fixed term in addition, multiplication and
exponentiation. Verification checks the two redundant fields against
the tape. In particular an arbitrary purported length cannot be used
to justify a shifted line reference.
-/
namespace LTF.B

def width : Tape → Nat
  | [] => 1
  | l :: p => 2^(l.code+1) * width p

theorem width_append (p q : Tape) : width (p ++ q) = width p * width q := by
  induction p with
  | nil => simp [width]
  | cons l p ih => rw [List.cons_append, width, ih, width, Nat.mul_assoc]

theorem tapeCode_cons (l : Line) (p : Tape) :
    tapeCode (l :: p) = cons l.code (tapeCode p) := rfl

private theorem cons_add (x y z : Nat) :
    cons x (y+z) = cons x y + 2^(x+1)*z := by
  rw [cons, cons, Nat.pow_succ, Nat.mul_add 2 y z, Nat.add_right_comm (2*y) (2*z) 1,
    Nat.mul_add, Nat.mul_assoc]

theorem tapeCode_append (p q : Tape) :
    tapeCode (p ++ q) = tapeCode p + width p * tapeCode q := by
  induction p with
  | nil => simp [width, tapeCode, encList]
  | cons l p ih =>
    rw [List.cons_append, tapeCode_cons, ih, cons_add, tapeCode_cons, width, Nat.mul_assoc]

/-- The width can be recovered by appending the raw one-bit suffix.
That suffix serves as arithmetic data only. -/
def widthCode (d : Nat) : Nat := appCode d 1 - d

private theorem append_bit (p : Tape) :
    encList id (p.map Line.code ++ [0]) = tapeCode p + width p := by
  induction p with
  | nil => rfl
  | cons l p ih =>
    simp only [List.map_cons, List.cons_append, encList, ih, id_eq, cons_add,
      tapeCode_cons, width]

private theorem reencode (p : Tape) : encList id (p.map Line.code) = tapeCode p := by
  induction p with
  | nil => rfl
  | cons l p ih => rw [List.map_cons, encList, ih, tapeCode_cons]; rfl

@[simp] theorem widthCode_tapeCode (p : Tape) : widthCode (tapeCode p) = width p := by
  have h := appCode_encList id (p.map Line.code) [0]
  rw [reencode, append_bit] at h
  change appCode (tapeCode p) 1 = _ at h
  rw [widthCode, h, Nat.add_sub_cancel_left]

theorem widthCode_pr : PR widthCode :=
  (PR.id.append (.const 1)).sub .id

theorem width_pr {p : Nat → Tape} (h : PR (fun n => tapeCode (p n))) :
    PR (fun n => width (p n)) :=
  (widthCode_pr.comp h).congr (fun _ => widthCode_tapeCode _)

def fields (d w n q : Nat) : Nat := node 0 [d,w,n,q]

def record (p : Tape) (a : Fm) : Nat := fields (tapeCode p) (width p) p.length a.code

theorem record_pr {p : Nat → Tape} {a : Nat → Fm} (hp : PR (fun n => tapeCode (p n)))
    (ha : PR (fun n => (a n).code)) : PR (fun n => record (p n) (a n)) := by
  have hn : PR (fun n => (p n).length) :=
    (PR.length.comp hp).congr (fun n => lenCode_encList Line.code (p n))
  exact (PR.const 0).pair (hp.pair ((width_pr hp).pair (hn.pair (ha.pair (.const 0)))))

/-- Prepend one line with output a and rule r to a newest-first tape. -/
def pushRecord (d w n a r : Nat) : Nat :=
  let l := node 0 [a,r]
  fields (cons l d) (2^(l+1) * w) (n+1) a

def singleRecord (o a : Nat) : Nat := pushRecord 0 1 0 a (node 0 [o])

def genRecord (d w n x a : Nat) : Nat :=
  pushRecord d w n (node 4 [x,a]) (node 2 [0,x,a])

/-- p concludes a → b and q concludes a. The new reference passes nq lines. -/
def mpRecord (dp wp np dq wq nq a b : Nat) : Nat :=
  pushRecord (dq + wq * dp) (wq * wp) (nq + np) b (node 1 [nq,0,a])

theorem pushRecord_eq (p : Tape) (a : Fm) (r : Rule) :
    pushRecord (tapeCode p) (width p) p.length a.code r.code =
      record (⟨a,r⟩ :: p) a := rfl

theorem singleRecord_eq (o : Origin) (a : Fm) :
    singleRecord o.code a.code = record (single o a) a := rfl

theorem genRecord_eq (p : Tape) (x : Nat) (a : Fm) :
    genRecord (tapeCode p) (width p) p.length x a.code =
      record (applyGen p x a) (.all x a) := rfl

theorem mpRecord_eq (p q : Tape) (a b : Fm) :
    mpRecord (tapeCode p) (width p) p.length (tapeCode q) (width q) q.length a.code b.code =
      record (applyMP p q a b) b := by
  rw [mpRecord, ← tapeCode_append, ← width_append, ← List.length_append]
  exact pushRecord_eq (q ++ p) b (.mp q.length 0 a)

/-- A numerical record is accepted only after checking the actual proof. -/
def recordOk (t : Theory) (r : Nat) : Bool :=
  match unNode r with
  | some (0, [d,w,n,q]) => Prf t d q && decide (w = widthCode d ∧ n = lenCode d)
  | _ => false

theorem recordOk_fields_iff {t : Theory} {d w n q : Nat} :
    recordOk t (fields d w n q) = true ↔
      Prf t d q = true ∧ w = widthCode d ∧ n = lenCode d := by
  simp [recordOk, fields]

@[simp] theorem recordOk_record (t : Theory) (p : Tape) (a : Fm) :
    recordOk t (record p a) = check t p a := by
  have hn : lenCode (tapeCode p) = p.length := lenCode_encList Line.code p
  simp [recordOk, record, fields, hn]

theorem recordOk_unpack {t : Theory} {d w n q : Nat} :
    recordOk t (fields d w n q) = true ↔
      ∃ (p : Tape) (a : Fm), d = tapeCode p ∧ w = width p ∧ n = p.length ∧
        q = a.code ∧ check t p a = true := by
  constructor
  · intro h
    obtain ⟨hp, rfl, rfl⟩ := recordOk_fields_iff.mp h
    obtain ⟨p, a, rfl, rfl, hc⟩ := Prf_iff.mp hp
    exact ⟨p, a, rfl, widthCode_tapeCode p, lenCode_encList Line.code p, rfl, hc⟩
  · rintro ⟨p, a, rfl, rfl, rfl, rfl, hc⟩
    exact (recordOk_record t p a).trans hc

theorem recordOk_iff {t : Theory} {r : Nat} : recordOk t r = true ↔
    ∃ (p : Tape) (a : Fm), r = record p a ∧ check t p a = true := by
  constructor
  · intro h
    unfold recordOk at h
    split at h
    · rename_i d w n q hu
      have hr := node_of_unNode hu
      rw [← hr]
      obtain ⟨p, a, rfl, rfl, rfl, rfl, hc⟩ :=
        recordOk_unpack.mp (show recordOk t (fields d w n q) = true by
          simp only [fields, hr, recordOk, hu, h])
      exact ⟨p, a, rfl, hc⟩
    · contradiction
  · rintro ⟨p,a,rfl,h⟩
    exact (recordOk_record t p a).trans h

theorem recordOk_single {t : Theory} {o : Origin} {a : Fm} (ho : o.read t = some a) :
    recordOk t (singleRecord o.code a.code) = true := by
  rw [singleRecord_eq, recordOk_record]
  exact single_correct ho

theorem recordOk_gen {t : Theory} {d w n a : Nat}
    (hp : recordOk t (fields d w n a) = true) (x : Nat) :
    recordOk t (genRecord d w n x a) = true := by
  obtain ⟨p,b,rfl,rfl,rfl,rfl,hcheck⟩ := recordOk_unpack.mp hp
  rw [genRecord_eq, recordOk_record]
  exact applyGen_correct x hcheck

private theorem read_imp {a : Fm} {x y : Nat} (h : node 3 [x,y] = a.code) :
    ∃ b c : Fm, a = .imp b c ∧ x = b.code ∧ y = c.code := by
  cases a <;> simp [Fm.code, node_inj] at h ⊢
  exact ⟨_, _, ⟨rfl,rfl⟩, h⟩

theorem recordOk_mp {t : Theory} {dp wp np dq wq nq a b : Nat}
    (hp : recordOk t (fields dp wp np (node 3 [a,b])) = true)
    (hq : recordOk t (fields dq wq nq a) = true) :
    recordOk t (mpRecord dp wp np dq wq nq a b) = true := by
  obtain ⟨p,c,rfl,rfl,rfl,hc,hp'⟩ := recordOk_unpack.mp hp
  obtain ⟨x,y,rfl,rfl,rfl⟩ := read_imp hc
  obtain ⟨q,z,rfl,rfl,rfl,hz,hq'⟩ := recordOk_unpack.mp hq
  cases Fm.code_inj.mp hz
  rw [mpRecord_eq, recordOk_record]
  exact applyMP_correct hp' hq'

end LTF.B
