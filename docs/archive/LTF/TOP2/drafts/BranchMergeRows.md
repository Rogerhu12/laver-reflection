import LTF.TOP2.BranchMergeWorld

/-!
# The four row operations survive matching

A box only needs to contain an ordered pair for each requested
combination. For that witness choose two raw members of the original
set and take the class of their original ordered pair.
-/
namespace LTF.TOP2.Branch.Merge.Base
variable {α : Type} {r : α → α → Prop} {x y z : α}
variable (L : Base r)

theorem double (h : G.Double r x y z) :
    G.Double L.mem (L.cls x) (L.cls y) (L.cls z) := by
  intro X
  constructor
  · intro hit
    obtain ⟨a,az,rfl⟩ := L.mem_cls.mp hit
    exact ((h a).mp az).imp (congrArg L.cls) (congrArg L.cls)
  rintro (rfl|rfl)
  · exact L.edge ((h x).mpr (.inl rfl))
  exact L.edge ((h y).mpr (.inr rfl))

theorem op (h : G.OP r x y z) :
    G.OP L.mem (L.cls x) (L.cls y) (L.cls z) := by
  obtain ⟨u,v,a,b,c⟩ := h
  exact ⟨L.cls u,L.cls v,L.double a,L.double b,L.double c⟩

theorem operations : G.Rows L.mem := by
  constructor
  · intro X Y
    obtain ⟨x,rfl⟩ := L.rep X
    obtain ⟨y,rfl⟩ := L.rep Y
    obtain ⟨z,h⟩ := L.rows.two x y
    exact ⟨L.cls z,L.double h⟩
  · intro X Y
    obtain ⟨x,rfl⟩ := L.rep X
    obtain ⟨y,rfl⟩ := L.rep Y
    obtain ⟨z,h⟩ := L.rows.join x y
    refine ⟨L.cls z,fun A => ⟨?_,?_⟩⟩
    · intro hit
      obtain ⟨a,az,rfl⟩ := L.mem_cls.mp hit
      exact ((h a).mp az).imp L.edge L.edge
    rintro (left|right)
    · obtain ⟨a,ax,rfl⟩ := L.mem_cls.mp left
      exact L.edge ((h a).mpr (.inl ax))
    obtain ⟨a,ay,rfl⟩ := L.mem_cls.mp right
    exact L.edge ((h a).mpr (.inr ay))
  · intro X
    obtain ⟨x,rfl⟩ := L.rep X
    obtain ⟨t,h,cl⟩ := L.rows.cover x
    exact ⟨L.cls t,L.edge h,L.closed cl⟩
  intro T
  obtain ⟨t,rfl⟩ := L.rep T
  obtain ⟨b,box⟩ := L.rows.box t
  refine ⟨L.cls b,?_⟩
  intro X Y hx hy
  obtain ⟨x,xt,rfl⟩ := L.mem_cls.mp hx
  obtain ⟨y,yt,rfl⟩ := L.mem_cls.mp hy
  obtain ⟨p,pb,q⟩ := box x y xt yt
  exact ⟨L.cls p,L.edge pb,L.op q⟩

theorem empty (h : ∀ x, ¬ r x z) : ∀ X, ¬ L.mem X (L.cls z) := by
  intro X e
  obtain ⟨x,hx,_⟩ := L.mem_cls.mp e
  exact h x hx

theorem separate {P : L.World → Prop}
    (cut : G.Slice r (fun z => P (L.cls z))) : G.Slice L.mem P := by
  intro X
  obtain ⟨x,rfl⟩ := L.rep X
  obtain ⟨y,f⟩ := cut x
  refine ⟨L.cls y,fun Z => ⟨?_,?_⟩⟩
  · intro hit
    obtain ⟨z,hz,rfl⟩ := L.mem_cls.mp hit
    obtain ⟨zx,p⟩ := (f z).mp hz
    exact ⟨L.edge zx,p⟩
  rintro ⟨hit,p⟩
  obtain ⟨z,hz,rfl⟩ := L.mem_cls.mp hit
  exact L.edge ((f z).mpr ⟨hz,p⟩)

#print axioms operations
#print axioms separate
end LTF.TOP2.Branch.Merge.Base
