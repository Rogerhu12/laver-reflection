import LTF.LD.Direct
import LTF.LD.Invert
import LTF.LD.Iterate

/-! D01–D02. The same checked suffix, conclusion and index are used
for all three lanes. Nothing here needs the interpretation of a level. -/
namespace LTF.LD
open Laver.Arith
open LTF.L1.Back

variable (r : I.Lines.Reading)

theorem conclusion : Proof (inner r) (.ex checked) := hasConclusion r

theorem tickets : HornCases r := ⟨invert r, iterate, single, offset⟩

theorem fixed : Proof (horn :: current r) equation := fromTicket r (tickets r)

theorem noSplice : Proof (current r) (.neg spliced) := exclude r

theorem alignCode : Proof (current r) equation := align r (scan r) (fixed r)

end LTF.LD
