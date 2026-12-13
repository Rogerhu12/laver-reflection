import LTF.A.TapeRule
import LTF.A.TapeJoin

/-! Each substitution instruction needs at most two earlier rows. -/
namespace LTF.A.Model.Sequence

variable {M : Type} [Ops M]

/-- Retain the witnesses of the instruction and isolate only its dependencies. -/
theorem rule_support {P : M → Prop} {r : M} (h : Rule P r) :
    (∀ Q, Rule Q r) ∨
    (∃ x, P x ∧ ∀ Q : M → Prop, Q x → Rule Q r) ∨
    (∃ x y, P x ∧ P y ∧ ∀ Q : M → Prop, Q x → Q y → Rule Q r) := by
  rcases h with drop | number | term | matrix
  · obtain ⟨a,i,s,e,base | ⟨x,b,j,ea,ei,hx⟩⟩ := drop
    · exact .inl fun _ => .inl ⟨a,i,s,e,.inl base⟩
    · exact .inr (.inl ⟨_,hx,fun _ g => .inl ⟨a,i,s,e,.inr ⟨x,b,j,ea,ei,g⟩⟩⟩)
  · obtain ⟨v,t,e,base | ⟨w,u,ev,et,hx⟩⟩ := number
    · exact .inl fun _ => .inr (.inl ⟨v,t,e,.inl base⟩)
    · exact .inr (.inl ⟨_,hx,fun _ g =>
        .inr (.inl ⟨v,t,e,.inr ⟨w,u,ev,et,g⟩⟩)⟩)
  · obtain ⟨a,d,t,u,e,var | zero | succ | binary⟩ := term
    · obtain ⟨i,et,bound | ⟨j,v,ei,⟨s,hx⟩,hy⟩⟩ := var
      · exact .inl fun _ => .inr (.inr (.inl ⟨a,d,t,u,e,.inl ⟨i,et,.inl bound⟩⟩))
      · exact .inr (.inr ⟨_,_,hx,hy,fun _ f g => .inr (.inr (.inl
          ⟨a,d,t,u,e,.inl ⟨i,et,.inr ⟨j,v,ei,⟨s,f⟩,g⟩⟩⟩))⟩)
    · exact .inl fun _ => .inr (.inr (.inl ⟨a,d,t,u,e,.inr (.inl zero)⟩))
    · obtain ⟨x,y,et,eu,hx⟩ := succ
      exact .inr (.inl ⟨_,hx,fun _ g => .inr (.inr (.inl
        ⟨a,d,t,u,e,.inr (.inr (.inl ⟨x,y,et,eu,g⟩))⟩))⟩)
    · obtain ⟨x,y,z,w,hx,hy,k⟩ := binary
      exact .inr (.inr ⟨_,_,hx,hy,fun _ f g => .inr (.inr (.inl
        ⟨a,d,t,u,e,.inr (.inr (.inr ⟨x,y,z,w,f,g,k⟩))⟩))⟩)
  · obtain ⟨a,d,p,q,e,bot | ⟨x,y,z,w,atom | conn | quant⟩⟩ := matrix
    · exact .inl fun _ => .inr (.inr (.inr ⟨a,d,p,q,e,.inl bot⟩))
    · obtain ⟨k,hx,hy⟩ := atom
      exact .inr (.inr ⟨_,_,hx,hy,fun _ f g => .inr (.inr (.inr
        ⟨a,d,p,q,e,.inr ⟨x,y,z,w,.inl ⟨k,f,g⟩⟩⟩))⟩)
    · obtain ⟨k,hx,hy⟩ := conn
      exact .inr (.inr ⟨_,_,hx,hy,fun _ f g => .inr (.inr (.inr
        ⟨a,d,p,q,e,.inr ⟨x,y,z,w,.inr (.inl ⟨k,f,g⟩)⟩⟩))⟩)
    · obtain ⟨k,hx,hy⟩ := quant
      exact .inr (.inr ⟨_,_,hx,hy,fun _ f g => .inr (.inr (.inr
        ⟨a,d,p,q,e,.inr ⟨x,y,z,w,.inr (.inr ⟨k,f,g⟩)⟩⟩))⟩)

theorem mono : Monotone (Rule (M := M)) := by
  intro P Q f z h
  rcases rule_support h with k | ⟨x,hx,k⟩ | ⟨x,y,hx,hy,k⟩
  · exact k Q
  · exact k Q (f x hx)
  · exact k Q (f x hx) (f y hy)

theorem close [IsPA M] (z : M) : Rule (Prov Rule) z → Prov Rule z := by
  intro h
  rcases rule_support h with k | ⟨x,hx,k⟩ | ⟨x,y,hx,hy,k⟩
  · exact emit mono (k _)
  · exact emitOne mono hx (k _ rfl)
  · exact emitTwo mono hx hy (k _ (.inl rfl) (.inr rfl))

end LTF.A.Model.Sequence
