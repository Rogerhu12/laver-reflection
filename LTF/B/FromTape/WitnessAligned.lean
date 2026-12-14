import LTF.C.AlignmentPieces
import LTF.B.FromTape.WitnessElementary
import LTF.B.FromTape.WitnessAlpha
import LTF.B.FromTape.WitnessNormal

/-! Alignment at the concrete E body. In the intermediate formula,
3 is used both for omega and for the source universe in disjoint
scopes. The target uses six distinct names. The only free name, 0,
is the same on the two sides. -/
namespace LTF.B.FromTape.Body.Witness
open LTF.C.Hilbert
open LTF.C.Hilbert.Formula
open LaverReflection (T N inc)
open Index (atBinder indices)

private def j1 := N 1
private def j2 := inc j1
private def j3 := inc j2
private def j4 := inc j3
private def j5 := inc j4
private def j6 := inc j5
private def j7 := inc j6

private def name (x : T) : Normal.Name x := ⟨Body.read (x 0),rfl⟩

private def rightOmega :=
  (Normal.kit.omegaSet (a := j1) (name j1) j4 (name j4)).val

private def rightLimit (a : T) :=
  (Normal.kit.lim (a := a) (name a) j4 (name j4)).val

private def rightStage (l v : T) :=
  (Normal.kit.stage (l := l) (v := v) (name l) (name v) j7 (name j7)).val

private def rightCritical :=
  (Normal.kit.crit (e := j6) (l := j2) (m := N 0)
    (name j6) (name j2) (Normal.numeral 0) j7 (name j7)).val

private def rightElement :=
  (Normal.kit.elem (e := j6) (v := j4) (w := j5)
    (name j6) (name j4) (name j5) j7 (name j7)).val

private def rightData := conj (rightStage j2 j4) (conj (rightStage j3 j5)
  (conj rightElement rightCritical))

private def rightHeights := conj rightOmega (conj (rightLimit j2) (conj (rightLimit j3)
    (conj (mem 1 2) (conj (mem 2 3) (ex 4 (ex 5 (ex 6 rightData)))))))

private theorem exactRight : fromB Reify.matrix = ex 1 (ex 2 (ex 3 rightHeights)) :=
  Normal.read Reify.tailFormula (Normal.kit.tail (m := N 0) (Normal.numeral 0))
    (N 1) (Normal.numeral 1)

private def omegaNormal (n w : Nat) :=
  (Normal.kit.omegaSet (a := N w) (Normal.numeral w) (N n) (Normal.numeral n)).val

private def limitNormal (a n : Nat) :=
  (Normal.kit.lim (a := N a) (Normal.numeral a) (N n) (Normal.numeral n)).val

private def levelNormal (n a v : Nat) :=
  (Normal.kit.stage (l := N a) (v := N v) (Normal.numeral a)
    (Normal.numeral v) (N n) (Normal.numeral n)).val

private def criticalNormal (n e l m : Nat) :=
  (Normal.kit.crit (e := N e) (l := N l) (m := N m) (Normal.numeral e)
    (Normal.numeral l) (Normal.numeral m) (N n) (Normal.numeral n)).val

private def elementNormal (n e v w : Nat) :=
  (Normal.kit.elem (e := N e) (v := N v) (w := N w) (Normal.numeral e)
    (Normal.numeral v) (Normal.numeral w) (N n) (Normal.numeral n)).val

private theorem readOmegaNormal (n w : Nat) :
    fromB (omegaAt n w) = omegaNormal n w :=
  Normal.read (Reify.syntaxKit.omegaSet (a := N w) ())
    (Normal.kit.omegaSet (a := N w) (Normal.numeral w)) (N n) (Normal.numeral n)

private theorem readLimitNormal (a n : Nat) :
    fromB (limitAt a n) = limitNormal a n :=
  Normal.read (Reify.syntaxKit.lim (a := N a) ())
    (Normal.kit.lim (a := N a) (Normal.numeral a)) (N n) (Normal.numeral n)

private theorem readLevelNormal (n a v : Nat) :
    fromB (levelAt n a v) = levelNormal n a v :=
  Normal.read (Reify.syntaxKit.stage (l := N a) (v := N v) () ())
    (Normal.kit.stage (l := N a) (v := N v) (Normal.numeral a) (Normal.numeral v))
      (N n) (Normal.numeral n)

private theorem readCriticalNormal (n e l m : Nat) :
    fromB (criticalAt n e l m) = criticalNormal n e l m :=
  Normal.read (Reify.syntaxKit.crit (e := N e) (l := N l) (m := N m) () () ())
    (Normal.kit.crit (e := N e) (l := N l) (m := N m)
      (Normal.numeral e) (Normal.numeral l) (Normal.numeral m))
    (N n) (Normal.numeral n)

private theorem readElementNormal (n e v w : Nat) :
    fromB (elementaryAt n e v w) = elementNormal n e v w :=
  Normal.read (Reify.syntaxKit.elem (e := N e) (v := N v) (w := N w) () () ())
    (Normal.kit.elem (e := N e) (v := N v) (w := N w)
      (Normal.numeral e) (Normal.numeral v) (Normal.numeral w))
    (N n) (Normal.numeral n)

private def leftH := atBinder 2 (atBinder 1 (atBinder 3 id))
private def rightH := atBinder 3 (atBinder 2 (atBinder 1 id))
private def leftD := atBinder 5 (atBinder 4 (atBinder 3 leftH))
private def rightD := atBinder 6 (atBinder 5 (atBinder 4 rightH))

private theorem joined {σ τ : Nat → Nat} {p q r s : Formula}
    (a : indices σ p = indices τ q) (b : indices σ r = indices τ s) :
    indices σ (conj p r) = indices τ (conj q s) := by
  simp only [conj,Index.indices,a,b]

private theorem closed3 {σ τ : Nat → Nat} (i j k a b c : Nat) {p q : Formula}
    (h : indices (atBinder k (atBinder j (atBinder i σ))) p =
      indices (atBinder c (atBinder b (atBinder a τ))) q) :
    indices σ (ex i (ex j (ex k p))) = indices τ (ex a (ex b (ex c q))) := by
  simp only [ex,Index.indices,h]

/- omegaSame: 92 nodes, 10 independently checked pieces.
Only finite Formula constructors and numeral names are normalized here. -/
alignment_root a0_0 (indices leftH (omegaNormal 4 3)) (indices rightH rightOmega)
alignment_part a0_1 a0_0 "0"
alignment_part a0_2 a0_1 "000"
alignment_part a0_3 a0_1 "001"
alignment_part a0_4 a0_3 "00"
alignment_part a0_5 a0_4 "00"
alignment_part a0_6 a0_4 "010"
alignment_part a0_7 a0_6 "00"
alignment_part a0_8 a0_6 "01"
alignment_part a0_9 a0_3 "01"
alignment_leaf a0_9
alignment_leaf a0_8
alignment_leaf a0_7
alignment_join a0_6 "allImp" a0_7 a0_8
alignment_leaf a0_5
alignment_join a0_4 "conj" a0_5 a0_6
alignment_join a0_3 "allImp" a0_4 a0_9
alignment_leaf a0_2
alignment_join a0_1 "iff" a0_2 a0_3
alignment_lift a0_0 "all" a0_1
private theorem omegaSame :
    indices leftH (omegaNormal 4 3) = indices rightH rightOmega :=
  a0_0_same

/- lowSame: 57 nodes, 7 independently checked pieces.
Only finite Formula constructors and numeral names are normalized here. -/
alignment_root a1_0 (indices leftH (limitNormal 1 3)) (indices rightH (rightLimit j2))
alignment_part a1_1 a1_0 "00"
alignment_part a1_2 a1_1 "00"
alignment_part a1_3 a1_1 "010"
alignment_part a1_4 a1_3 "00"
alignment_part a1_5 a1_3 "010"
alignment_part a1_6 a1_0 "010"
alignment_leaf a1_6
alignment_leaf a1_5
alignment_leaf a1_4
alignment_join a1_3 "conj" a1_4 a1_5
alignment_leaf a1_2
alignment_join a1_1 "conj" a1_2 a1_3
alignment_join a1_0 "conj" a1_1 a1_6
private theorem lowSame :
    indices leftH (limitNormal 1 3) = indices rightH (rightLimit j2) :=
  a1_0_same

/- highSame: 57 nodes, 7 independently checked pieces.
Only finite Formula constructors and numeral names are normalized here. -/
alignment_root a2_0 (indices leftH (limitNormal 2 3)) (indices rightH (rightLimit j3))
alignment_part a2_1 a2_0 "00"
alignment_part a2_2 a2_1 "00"
alignment_part a2_3 a2_1 "010"
alignment_part a2_4 a2_3 "00"
alignment_part a2_5 a2_3 "010"
alignment_part a2_6 a2_0 "010"
alignment_leaf a2_6
alignment_leaf a2_5
alignment_leaf a2_4
alignment_join a2_3 "conj" a2_4 a2_5
alignment_leaf a2_2
alignment_join a2_1 "conj" a2_2 a2_3
alignment_join a2_0 "conj" a2_1 a2_6
private theorem highSame :
    indices leftH (limitNormal 2 3) = indices rightH (rightLimit j3) :=
  a2_0_same

/- domainSame: 566 nodes, 87 independently checked pieces.
Only finite Formula constructors and numeral names are normalized here. -/
alignment_root a3_0 (indices leftD (levelNormal 6 1 3)) (indices rightD (rightStage j2 j4))
alignment_part a3_1 a3_0 "000"
alignment_part a3_2 a3_1 "000"
alignment_part a3_3 a3_2 "00"
alignment_part a3_4 a3_2 "010"
alignment_part a3_5 a3_4 "00"
alignment_part a3_6 a3_5 "00"
alignment_part a3_7 a3_6 "00"
alignment_part a3_8 a3_6 "01"
alignment_part a3_9 a3_8 "000"
alignment_part a3_10 a3_9 "00"
alignment_part a3_11 a3_9 "010"
alignment_part a3_12 a3_11 "000"
alignment_part a3_13 a3_12 "000"
alignment_part a3_14 a3_13 "000"
alignment_part a3_15 a3_14 "00"
alignment_part a3_16 a3_14 "010"
alignment_part a3_17 a3_16 "00"
alignment_part a3_18 a3_16 "010"
alignment_part a3_19 a3_5 "010"
alignment_part a3_20 a3_19 "00"
alignment_part a3_21 a3_19 "01"
alignment_part a3_22 a3_21 "000"
alignment_part a3_23 a3_22 "00"
alignment_part a3_24 a3_23 "000"
alignment_part a3_25 a3_24 "00"
alignment_part a3_26 a3_24 "010"
alignment_part a3_27 a3_26 "000"
alignment_part a3_28 a3_27 "000"
alignment_part a3_29 a3_28 "00"
alignment_part a3_30 a3_28 "010"
alignment_part a3_31 a3_30 "00"
alignment_part a3_32 a3_30 "010"
alignment_part a3_33 a3_22 "010"
alignment_part a3_34 a3_33 "00"
alignment_part a3_35 a3_34 "000"
alignment_part a3_36 a3_35 "00"
alignment_part a3_37 a3_35 "010"
alignment_part a3_38 a3_37 "000"
alignment_part a3_39 a3_38 "000"
alignment_part a3_40 a3_39 "00"
alignment_part a3_41 a3_39 "010"
alignment_part a3_42 a3_41 "00"
alignment_part a3_43 a3_41 "010"
alignment_part a3_44 a3_33 "01"
alignment_part a3_45 a3_4 "010"
alignment_part a3_46 a3_45 "00"
alignment_part a3_47 a3_46 "000"
alignment_part a3_48 a3_47 "00"
alignment_part a3_49 a3_47 "010"
alignment_part a3_50 a3_49 "000"
alignment_part a3_51 a3_50 "000"
alignment_part a3_52 a3_51 "00"
alignment_part a3_53 a3_51 "010"
alignment_part a3_54 a3_53 "00"
alignment_part a3_55 a3_53 "010"
alignment_part a3_56 a3_45 "010"
alignment_part a3_57 a3_56 "0"
alignment_part a3_58 a3_57 "00"
alignment_part a3_59 a3_58 "000"
alignment_part a3_60 a3_59 "00"
alignment_part a3_61 a3_59 "010"
alignment_part a3_62 a3_61 "000"
alignment_part a3_63 a3_62 "000"
alignment_part a3_64 a3_63 "00"
alignment_part a3_65 a3_63 "010"
alignment_part a3_66 a3_65 "00"
alignment_part a3_67 a3_65 "010"
alignment_part a3_68 a3_57 "01"
alignment_part a3_69 a3_68 "0"
alignment_part a3_70 a3_69 "000"
alignment_part a3_71 a3_69 "001"
alignment_part a3_72 a3_71 "000"
alignment_part a3_73 a3_72 "00"
alignment_part a3_74 a3_72 "010"
alignment_part a3_75 a3_74 "000"
alignment_part a3_76 a3_75 "00"
alignment_part a3_77 a3_76 "000"
alignment_part a3_78 a3_77 "00"
alignment_part a3_79 a3_77 "010"
alignment_part a3_80 a3_79 "000"
alignment_part a3_81 a3_80 "000"
alignment_part a3_82 a3_81 "00"
alignment_part a3_83 a3_81 "010"
alignment_part a3_84 a3_83 "00"
alignment_part a3_85 a3_83 "010"
alignment_part a3_86 a3_75 "010"
alignment_leaf a3_86
alignment_leaf a3_85
alignment_leaf a3_84
alignment_join a3_83 "conj" a3_84 a3_85
alignment_leaf a3_82
alignment_join a3_81 "conj" a3_82 a3_83
alignment_lift a3_80 "ex" a3_81
alignment_lift a3_79 "ex" a3_80
alignment_leaf a3_78
alignment_join a3_77 "conj" a3_78 a3_79
alignment_lift a3_76 "ex" a3_77
alignment_join a3_75 "conj" a3_76 a3_86
alignment_lift a3_74 "ex" a3_75
alignment_leaf a3_73
alignment_join a3_72 "conj" a3_73 a3_74
alignment_lift a3_71 "ex" a3_72
alignment_leaf a3_70
alignment_join a3_69 "iff" a3_70 a3_71
alignment_lift a3_68 "all" a3_69
alignment_leaf a3_67
alignment_leaf a3_66
alignment_join a3_65 "conj" a3_66 a3_67
alignment_leaf a3_64
alignment_join a3_63 "conj" a3_64 a3_65
alignment_lift a3_62 "ex" a3_63
alignment_lift a3_61 "ex" a3_62
alignment_leaf a3_60
alignment_join a3_59 "conj" a3_60 a3_61
alignment_lift a3_58 "ex" a3_59
alignment_join a3_57 "allImp" a3_58 a3_68
alignment_lift a3_56 "all" a3_57
alignment_leaf a3_55
alignment_leaf a3_54
alignment_join a3_53 "conj" a3_54 a3_55
alignment_leaf a3_52
alignment_join a3_51 "conj" a3_52 a3_53
alignment_lift a3_50 "ex" a3_51
alignment_lift a3_49 "ex" a3_50
alignment_leaf a3_48
alignment_join a3_47 "conj" a3_48 a3_49
alignment_lift a3_46 "ex" a3_47
alignment_join a3_45 "conj" a3_46 a3_56
alignment_leaf a3_44
alignment_leaf a3_43
alignment_leaf a3_42
alignment_join a3_41 "conj" a3_42 a3_43
alignment_leaf a3_40
alignment_join a3_39 "conj" a3_40 a3_41
alignment_lift a3_38 "ex" a3_39
alignment_lift a3_37 "ex" a3_38
alignment_leaf a3_36
alignment_join a3_35 "conj" a3_36 a3_37
alignment_lift a3_34 "ex" a3_35
alignment_join a3_33 "allImp" a3_34 a3_44
alignment_leaf a3_32
alignment_leaf a3_31
alignment_join a3_30 "conj" a3_31 a3_32
alignment_leaf a3_29
alignment_join a3_28 "conj" a3_29 a3_30
alignment_lift a3_27 "ex" a3_28
alignment_lift a3_26 "ex" a3_27
alignment_leaf a3_25
alignment_join a3_24 "conj" a3_25 a3_26
alignment_lift a3_23 "ex" a3_24
alignment_join a3_22 "conj" a3_23 a3_33
alignment_lift a3_21 "ex" a3_22
alignment_leaf a3_20
alignment_join a3_19 "allImp" a3_20 a3_21
alignment_leaf a3_18
alignment_leaf a3_17
alignment_join a3_16 "conj" a3_17 a3_18
alignment_leaf a3_15
alignment_join a3_14 "conj" a3_15 a3_16
alignment_lift a3_13 "ex" a3_14
alignment_lift a3_12 "ex" a3_13
alignment_lift a3_11 "ex" a3_12
alignment_leaf a3_10
alignment_join a3_9 "conj" a3_10 a3_11
alignment_lift a3_8 "ex" a3_9
alignment_leaf a3_7
alignment_join a3_6 "allImp" a3_7 a3_8
alignment_join a3_5 "conj" a3_6 a3_19
alignment_join a3_4 "conj" a3_5 a3_45
alignment_leaf a3_3
alignment_join a3_2 "conj" a3_3 a3_4
alignment_lift a3_1 "ex" a3_2
alignment_lift a3_0 "ex" a3_1
private theorem domainSame :
    indices leftD (levelNormal 6 1 3) = indices rightD (rightStage j2 j4) :=
  a3_0_same

/- targetSame: 566 nodes, 87 independently checked pieces.
Only finite Formula constructors and numeral names are normalized here. -/
alignment_root a4_0 (indices leftD (levelNormal 6 2 4)) (indices rightD (rightStage j3 j5))
alignment_part a4_1 a4_0 "000"
alignment_part a4_2 a4_1 "000"
alignment_part a4_3 a4_2 "00"
alignment_part a4_4 a4_2 "010"
alignment_part a4_5 a4_4 "00"
alignment_part a4_6 a4_5 "00"
alignment_part a4_7 a4_6 "00"
alignment_part a4_8 a4_6 "01"
alignment_part a4_9 a4_8 "000"
alignment_part a4_10 a4_9 "00"
alignment_part a4_11 a4_9 "010"
alignment_part a4_12 a4_11 "000"
alignment_part a4_13 a4_12 "000"
alignment_part a4_14 a4_13 "000"
alignment_part a4_15 a4_14 "00"
alignment_part a4_16 a4_14 "010"
alignment_part a4_17 a4_16 "00"
alignment_part a4_18 a4_16 "010"
alignment_part a4_19 a4_5 "010"
alignment_part a4_20 a4_19 "00"
alignment_part a4_21 a4_19 "01"
alignment_part a4_22 a4_21 "000"
alignment_part a4_23 a4_22 "00"
alignment_part a4_24 a4_23 "000"
alignment_part a4_25 a4_24 "00"
alignment_part a4_26 a4_24 "010"
alignment_part a4_27 a4_26 "000"
alignment_part a4_28 a4_27 "000"
alignment_part a4_29 a4_28 "00"
alignment_part a4_30 a4_28 "010"
alignment_part a4_31 a4_30 "00"
alignment_part a4_32 a4_30 "010"
alignment_part a4_33 a4_22 "010"
alignment_part a4_34 a4_33 "00"
alignment_part a4_35 a4_34 "000"
alignment_part a4_36 a4_35 "00"
alignment_part a4_37 a4_35 "010"
alignment_part a4_38 a4_37 "000"
alignment_part a4_39 a4_38 "000"
alignment_part a4_40 a4_39 "00"
alignment_part a4_41 a4_39 "010"
alignment_part a4_42 a4_41 "00"
alignment_part a4_43 a4_41 "010"
alignment_part a4_44 a4_33 "01"
alignment_part a4_45 a4_4 "010"
alignment_part a4_46 a4_45 "00"
alignment_part a4_47 a4_46 "000"
alignment_part a4_48 a4_47 "00"
alignment_part a4_49 a4_47 "010"
alignment_part a4_50 a4_49 "000"
alignment_part a4_51 a4_50 "000"
alignment_part a4_52 a4_51 "00"
alignment_part a4_53 a4_51 "010"
alignment_part a4_54 a4_53 "00"
alignment_part a4_55 a4_53 "010"
alignment_part a4_56 a4_45 "010"
alignment_part a4_57 a4_56 "0"
alignment_part a4_58 a4_57 "00"
alignment_part a4_59 a4_58 "000"
alignment_part a4_60 a4_59 "00"
alignment_part a4_61 a4_59 "010"
alignment_part a4_62 a4_61 "000"
alignment_part a4_63 a4_62 "000"
alignment_part a4_64 a4_63 "00"
alignment_part a4_65 a4_63 "010"
alignment_part a4_66 a4_65 "00"
alignment_part a4_67 a4_65 "010"
alignment_part a4_68 a4_57 "01"
alignment_part a4_69 a4_68 "0"
alignment_part a4_70 a4_69 "000"
alignment_part a4_71 a4_69 "001"
alignment_part a4_72 a4_71 "000"
alignment_part a4_73 a4_72 "00"
alignment_part a4_74 a4_72 "010"
alignment_part a4_75 a4_74 "000"
alignment_part a4_76 a4_75 "00"
alignment_part a4_77 a4_76 "000"
alignment_part a4_78 a4_77 "00"
alignment_part a4_79 a4_77 "010"
alignment_part a4_80 a4_79 "000"
alignment_part a4_81 a4_80 "000"
alignment_part a4_82 a4_81 "00"
alignment_part a4_83 a4_81 "010"
alignment_part a4_84 a4_83 "00"
alignment_part a4_85 a4_83 "010"
alignment_part a4_86 a4_75 "010"
alignment_leaf a4_86
alignment_leaf a4_85
alignment_leaf a4_84
alignment_join a4_83 "conj" a4_84 a4_85
alignment_leaf a4_82
alignment_join a4_81 "conj" a4_82 a4_83
alignment_lift a4_80 "ex" a4_81
alignment_lift a4_79 "ex" a4_80
alignment_leaf a4_78
alignment_join a4_77 "conj" a4_78 a4_79
alignment_lift a4_76 "ex" a4_77
alignment_join a4_75 "conj" a4_76 a4_86
alignment_lift a4_74 "ex" a4_75
alignment_leaf a4_73
alignment_join a4_72 "conj" a4_73 a4_74
alignment_lift a4_71 "ex" a4_72
alignment_leaf a4_70
alignment_join a4_69 "iff" a4_70 a4_71
alignment_lift a4_68 "all" a4_69
alignment_leaf a4_67
alignment_leaf a4_66
alignment_join a4_65 "conj" a4_66 a4_67
alignment_leaf a4_64
alignment_join a4_63 "conj" a4_64 a4_65
alignment_lift a4_62 "ex" a4_63
alignment_lift a4_61 "ex" a4_62
alignment_leaf a4_60
alignment_join a4_59 "conj" a4_60 a4_61
alignment_lift a4_58 "ex" a4_59
alignment_join a4_57 "allImp" a4_58 a4_68
alignment_lift a4_56 "all" a4_57
alignment_leaf a4_55
alignment_leaf a4_54
alignment_join a4_53 "conj" a4_54 a4_55
alignment_leaf a4_52
alignment_join a4_51 "conj" a4_52 a4_53
alignment_lift a4_50 "ex" a4_51
alignment_lift a4_49 "ex" a4_50
alignment_leaf a4_48
alignment_join a4_47 "conj" a4_48 a4_49
alignment_lift a4_46 "ex" a4_47
alignment_join a4_45 "conj" a4_46 a4_56
alignment_leaf a4_44
alignment_leaf a4_43
alignment_leaf a4_42
alignment_join a4_41 "conj" a4_42 a4_43
alignment_leaf a4_40
alignment_join a4_39 "conj" a4_40 a4_41
alignment_lift a4_38 "ex" a4_39
alignment_lift a4_37 "ex" a4_38
alignment_leaf a4_36
alignment_join a4_35 "conj" a4_36 a4_37
alignment_lift a4_34 "ex" a4_35
alignment_join a4_33 "allImp" a4_34 a4_44
alignment_leaf a4_32
alignment_leaf a4_31
alignment_join a4_30 "conj" a4_31 a4_32
alignment_leaf a4_29
alignment_join a4_28 "conj" a4_29 a4_30
alignment_lift a4_27 "ex" a4_28
alignment_lift a4_26 "ex" a4_27
alignment_leaf a4_25
alignment_join a4_24 "conj" a4_25 a4_26
alignment_lift a4_23 "ex" a4_24
alignment_join a4_22 "conj" a4_23 a4_33
alignment_lift a4_21 "ex" a4_22
alignment_leaf a4_20
alignment_join a4_19 "allImp" a4_20 a4_21
alignment_leaf a4_18
alignment_leaf a4_17
alignment_join a4_16 "conj" a4_17 a4_18
alignment_leaf a4_15
alignment_join a4_14 "conj" a4_15 a4_16
alignment_lift a4_13 "ex" a4_14
alignment_lift a4_12 "ex" a4_13
alignment_lift a4_11 "ex" a4_12
alignment_leaf a4_10
alignment_join a4_9 "conj" a4_10 a4_11
alignment_lift a4_8 "ex" a4_9
alignment_leaf a4_7
alignment_join a4_6 "allImp" a4_7 a4_8
alignment_join a4_5 "conj" a4_6 a4_19
alignment_join a4_4 "conj" a4_5 a4_45
alignment_leaf a4_3
alignment_join a4_2 "conj" a4_3 a4_4
alignment_lift a4_1 "ex" a4_2
alignment_lift a4_0 "ex" a4_1
private theorem targetSame :
    indices leftD (levelNormal 6 2 4) = indices rightD (rightStage j3 j5) :=
  a4_0_same

/- chainSame: 827 nodes, 144 independently checked pieces.
Only finite Formula constructors and numeral names are normalized here. -/
alignment_root a5_0 (indices leftD (criticalNormal 6 5 1 0)) (indices rightD rightCritical)
alignment_part a5_1 a5_0 "000"
alignment_part a5_2 a5_1 "000"
alignment_part a5_3 a5_2 "00"
alignment_part a5_4 a5_2 "010"
alignment_part a5_5 a5_4 "00"
alignment_part a5_6 a5_5 "00"
alignment_part a5_7 a5_6 "00"
alignment_part a5_8 a5_7 "00"
alignment_part a5_9 a5_7 "01"
alignment_part a5_10 a5_9 "000"
alignment_part a5_11 a5_10 "00"
alignment_part a5_12 a5_10 "010"
alignment_part a5_13 a5_12 "000"
alignment_part a5_14 a5_13 "000"
alignment_part a5_15 a5_14 "000"
alignment_part a5_16 a5_15 "00"
alignment_part a5_17 a5_15 "010"
alignment_part a5_18 a5_17 "00"
alignment_part a5_19 a5_17 "010"
alignment_part a5_20 a5_6 "010"
alignment_part a5_21 a5_20 "00"
alignment_part a5_22 a5_20 "01"
alignment_part a5_23 a5_22 "000"
alignment_part a5_24 a5_23 "00"
alignment_part a5_25 a5_24 "000"
alignment_part a5_26 a5_25 "00"
alignment_part a5_27 a5_25 "010"
alignment_part a5_28 a5_27 "000"
alignment_part a5_29 a5_28 "000"
alignment_part a5_30 a5_29 "00"
alignment_part a5_31 a5_29 "010"
alignment_part a5_32 a5_31 "00"
alignment_part a5_33 a5_31 "010"
alignment_part a5_34 a5_23 "010"
alignment_part a5_35 a5_34 "00"
alignment_part a5_36 a5_35 "000"
alignment_part a5_37 a5_36 "00"
alignment_part a5_38 a5_36 "010"
alignment_part a5_39 a5_38 "000"
alignment_part a5_40 a5_39 "000"
alignment_part a5_41 a5_40 "00"
alignment_part a5_42 a5_40 "010"
alignment_part a5_43 a5_42 "00"
alignment_part a5_44 a5_42 "010"
alignment_part a5_45 a5_34 "01"
alignment_part a5_46 a5_5 "010"
alignment_part a5_47 a5_46 "0"
alignment_part a5_48 a5_47 "00"
alignment_part a5_49 a5_48 "000"
alignment_part a5_50 a5_49 "00"
alignment_part a5_51 a5_49 "010"
alignment_part a5_52 a5_51 "000"
alignment_part a5_53 a5_52 "000"
alignment_part a5_54 a5_53 "00"
alignment_part a5_55 a5_53 "010"
alignment_part a5_56 a5_55 "00"
alignment_part a5_57 a5_55 "010"
alignment_part a5_58 a5_47 "01"
alignment_part a5_59 a5_4 "010"
alignment_part a5_60 a5_59 "00"
alignment_part a5_61 a5_60 "000"
alignment_part a5_62 a5_61 "000"
alignment_part a5_63 a5_62 "00"
alignment_part a5_64 a5_62 "010"
alignment_part a5_65 a5_64 "00"
alignment_part a5_66 a5_65 "000"
alignment_part a5_67 a5_66 "00"
alignment_part a5_68 a5_66 "010"
alignment_part a5_69 a5_68 "000"
alignment_part a5_70 a5_69 "000"
alignment_part a5_71 a5_70 "00"
alignment_part a5_72 a5_70 "010"
alignment_part a5_73 a5_72 "00"
alignment_part a5_74 a5_72 "010"
alignment_part a5_75 a5_64 "010"
alignment_part a5_76 a5_75 "00"
alignment_part a5_77 a5_76 "00"
alignment_part a5_78 a5_76 "010"
alignment_part a5_79 a5_78 "00"
alignment_part a5_80 a5_78 "010"
alignment_part a5_81 a5_75 "010"
alignment_part a5_82 a5_81 "00"
alignment_part a5_83 a5_82 "0"
alignment_part a5_84 a5_83 "000"
alignment_part a5_85 a5_84 "00"
alignment_part a5_86 a5_84 "010"
alignment_part a5_87 a5_86 "000"
alignment_part a5_88 a5_87 "000"
alignment_part a5_89 a5_88 "00"
alignment_part a5_90 a5_88 "010"
alignment_part a5_91 a5_90 "00"
alignment_part a5_92 a5_90 "010"
alignment_part a5_93 a5_81 "010"
alignment_part a5_94 a5_93 "00"
alignment_part a5_95 a5_93 "01"
alignment_part a5_96 a5_95 "000"
alignment_part a5_97 a5_96 "00"
alignment_part a5_98 a5_96 "010"
alignment_part a5_99 a5_98 "000"
alignment_part a5_100 a5_99 "000"
alignment_part a5_101 a5_100 "00"
alignment_part a5_102 a5_100 "010"
alignment_part a5_103 a5_102 "00"
alignment_part a5_104 a5_102 "010"
alignment_part a5_105 a5_59 "010"
alignment_part a5_106 a5_105 "00"
alignment_part a5_107 a5_105 "01"
alignment_part a5_108 a5_107 "000"
alignment_part a5_109 a5_108 "000"
alignment_part a5_110 a5_109 "000"
alignment_part a5_111 a5_110 "00"
alignment_part a5_112 a5_110 "010"
alignment_part a5_113 a5_112 "00"
alignment_part a5_114 a5_113 "000"
alignment_part a5_115 a5_114 "00"
alignment_part a5_116 a5_114 "010"
alignment_part a5_117 a5_116 "000"
alignment_part a5_118 a5_117 "000"
alignment_part a5_119 a5_118 "00"
alignment_part a5_120 a5_118 "010"
alignment_part a5_121 a5_120 "00"
alignment_part a5_122 a5_120 "010"
alignment_part a5_123 a5_112 "010"
alignment_part a5_124 a5_123 "00"
alignment_part a5_125 a5_124 "000"
alignment_part a5_126 a5_125 "00"
alignment_part a5_127 a5_125 "010"
alignment_part a5_128 a5_127 "000"
alignment_part a5_129 a5_128 "000"
alignment_part a5_130 a5_129 "00"
alignment_part a5_131 a5_129 "010"
alignment_part a5_132 a5_131 "00"
alignment_part a5_133 a5_131 "010"
alignment_part a5_134 a5_123 "010"
alignment_part a5_135 a5_134 "000"
alignment_part a5_136 a5_135 "00"
alignment_part a5_137 a5_135 "010"
alignment_part a5_138 a5_137 "000"
alignment_part a5_139 a5_138 "000"
alignment_part a5_140 a5_139 "00"
alignment_part a5_141 a5_139 "010"
alignment_part a5_142 a5_141 "00"
alignment_part a5_143 a5_141 "010"
alignment_leaf a5_143
alignment_leaf a5_142
alignment_join a5_141 "conj" a5_142 a5_143
alignment_leaf a5_140
alignment_join a5_139 "conj" a5_140 a5_141
alignment_lift a5_138 "ex" a5_139
alignment_lift a5_137 "ex" a5_138
alignment_leaf a5_136
alignment_join a5_135 "conj" a5_136 a5_137
alignment_lift a5_134 "ex" a5_135
alignment_leaf a5_133
alignment_leaf a5_132
alignment_join a5_131 "conj" a5_132 a5_133
alignment_leaf a5_130
alignment_join a5_129 "conj" a5_130 a5_131
alignment_lift a5_128 "ex" a5_129
alignment_lift a5_127 "ex" a5_128
alignment_leaf a5_126
alignment_join a5_125 "conj" a5_126 a5_127
alignment_lift a5_124 "ex" a5_125
alignment_join a5_123 "conj" a5_124 a5_134
alignment_leaf a5_122
alignment_leaf a5_121
alignment_join a5_120 "conj" a5_121 a5_122
alignment_leaf a5_119
alignment_join a5_118 "conj" a5_119 a5_120
alignment_lift a5_117 "ex" a5_118
alignment_lift a5_116 "ex" a5_117
alignment_leaf a5_115
alignment_join a5_114 "conj" a5_115 a5_116
alignment_lift a5_113 "ex" a5_114
alignment_join a5_112 "conj" a5_113 a5_123
alignment_leaf a5_111
alignment_join a5_110 "conj" a5_111 a5_112
alignment_lift a5_109 "ex" a5_110
alignment_lift a5_108 "ex" a5_109
alignment_lift a5_107 "ex" a5_108
alignment_leaf a5_106
alignment_join a5_105 "allImp" a5_106 a5_107
alignment_leaf a5_104
alignment_leaf a5_103
alignment_join a5_102 "conj" a5_103 a5_104
alignment_leaf a5_101
alignment_join a5_100 "conj" a5_101 a5_102
alignment_lift a5_99 "ex" a5_100
alignment_lift a5_98 "ex" a5_99
alignment_leaf a5_97
alignment_join a5_96 "conj" a5_97 a5_98
alignment_lift a5_95 "ex" a5_96
alignment_leaf a5_94
alignment_join a5_93 "allImp" a5_94 a5_95
alignment_leaf a5_92
alignment_leaf a5_91
alignment_join a5_90 "conj" a5_91 a5_92
alignment_leaf a5_89
alignment_join a5_88 "conj" a5_89 a5_90
alignment_lift a5_87 "ex" a5_88
alignment_lift a5_86 "ex" a5_87
alignment_leaf a5_85
alignment_join a5_84 "conj" a5_85 a5_86
alignment_lift a5_83 "ex" a5_84
alignment_lift a5_82 "neg" a5_83
alignment_join a5_81 "conj" a5_82 a5_93
alignment_leaf a5_80
alignment_leaf a5_79
alignment_join a5_78 "conj" a5_79 a5_80
alignment_leaf a5_77
alignment_join a5_76 "conj" a5_77 a5_78
alignment_join a5_75 "conj" a5_76 a5_81
alignment_leaf a5_74
alignment_leaf a5_73
alignment_join a5_72 "conj" a5_73 a5_74
alignment_leaf a5_71
alignment_join a5_70 "conj" a5_71 a5_72
alignment_lift a5_69 "ex" a5_70
alignment_lift a5_68 "ex" a5_69
alignment_leaf a5_67
alignment_join a5_66 "conj" a5_67 a5_68
alignment_lift a5_65 "ex" a5_66
alignment_join a5_64 "conj" a5_65 a5_75
alignment_leaf a5_63
alignment_join a5_62 "conj" a5_63 a5_64
alignment_lift a5_61 "ex" a5_62
alignment_lift a5_60 "ex" a5_61
alignment_join a5_59 "conj" a5_60 a5_105
alignment_leaf a5_58
alignment_leaf a5_57
alignment_leaf a5_56
alignment_join a5_55 "conj" a5_56 a5_57
alignment_leaf a5_54
alignment_join a5_53 "conj" a5_54 a5_55
alignment_lift a5_52 "ex" a5_53
alignment_lift a5_51 "ex" a5_52
alignment_leaf a5_50
alignment_join a5_49 "conj" a5_50 a5_51
alignment_lift a5_48 "ex" a5_49
alignment_join a5_47 "allImp" a5_48 a5_58
alignment_lift a5_46 "all" a5_47
alignment_leaf a5_45
alignment_leaf a5_44
alignment_leaf a5_43
alignment_join a5_42 "conj" a5_43 a5_44
alignment_leaf a5_41
alignment_join a5_40 "conj" a5_41 a5_42
alignment_lift a5_39 "ex" a5_40
alignment_lift a5_38 "ex" a5_39
alignment_leaf a5_37
alignment_join a5_36 "conj" a5_37 a5_38
alignment_lift a5_35 "ex" a5_36
alignment_join a5_34 "allImp" a5_35 a5_45
alignment_leaf a5_33
alignment_leaf a5_32
alignment_join a5_31 "conj" a5_32 a5_33
alignment_leaf a5_30
alignment_join a5_29 "conj" a5_30 a5_31
alignment_lift a5_28 "ex" a5_29
alignment_lift a5_27 "ex" a5_28
alignment_leaf a5_26
alignment_join a5_25 "conj" a5_26 a5_27
alignment_lift a5_24 "ex" a5_25
alignment_join a5_23 "conj" a5_24 a5_34
alignment_lift a5_22 "ex" a5_23
alignment_leaf a5_21
alignment_join a5_20 "allImp" a5_21 a5_22
alignment_leaf a5_19
alignment_leaf a5_18
alignment_join a5_17 "conj" a5_18 a5_19
alignment_leaf a5_16
alignment_join a5_15 "conj" a5_16 a5_17
alignment_lift a5_14 "ex" a5_15
alignment_lift a5_13 "ex" a5_14
alignment_lift a5_12 "ex" a5_13
alignment_leaf a5_11
alignment_join a5_10 "conj" a5_11 a5_12
alignment_lift a5_9 "ex" a5_10
alignment_leaf a5_8
alignment_join a5_7 "allImp" a5_8 a5_9
alignment_join a5_6 "conj" a5_7 a5_20
alignment_join a5_5 "conj" a5_6 a5_46
alignment_join a5_4 "conj" a5_5 a5_59
alignment_leaf a5_3
alignment_join a5_2 "conj" a5_3 a5_4
alignment_lift a5_1 "ex" a5_2
alignment_lift a5_0 "ex" a5_1
private theorem chainSame :
    indices leftD (criticalNormal 6 5 1 0) = indices rightD rightCritical :=
  a5_0_same

/- elementSame: 11795 nodes, 1517 independently checked pieces.
Only finite Formula constructors and numeral names are normalized here. -/
alignment_root a6_0 (indices leftD (elementNormal 6 5 3 4)) (indices rightD rightElement)
alignment_part a6_1 a6_0 "00"
alignment_part a6_2 a6_1 "00"
alignment_part a6_3 a6_2 "00"
alignment_part a6_4 a6_3 "00"
alignment_part a6_5 a6_3 "01"
alignment_part a6_6 a6_5 "000"
alignment_part a6_7 a6_6 "00"
alignment_part a6_8 a6_6 "010"
alignment_part a6_9 a6_8 "000"
alignment_part a6_10 a6_9 "000"
alignment_part a6_11 a6_10 "000"
alignment_part a6_12 a6_11 "00"
alignment_part a6_13 a6_11 "010"
alignment_part a6_14 a6_13 "00"
alignment_part a6_15 a6_13 "010"
alignment_part a6_16 a6_2 "010"
alignment_part a6_17 a6_16 "00"
alignment_part a6_18 a6_16 "01"
alignment_part a6_19 a6_18 "000"
alignment_part a6_20 a6_19 "00"
alignment_part a6_21 a6_20 "000"
alignment_part a6_22 a6_21 "00"
alignment_part a6_23 a6_21 "010"
alignment_part a6_24 a6_23 "000"
alignment_part a6_25 a6_24 "000"
alignment_part a6_26 a6_25 "00"
alignment_part a6_27 a6_25 "010"
alignment_part a6_28 a6_27 "00"
alignment_part a6_29 a6_27 "010"
alignment_part a6_30 a6_19 "010"
alignment_part a6_31 a6_30 "00"
alignment_part a6_32 a6_31 "000"
alignment_part a6_33 a6_32 "00"
alignment_part a6_34 a6_32 "010"
alignment_part a6_35 a6_34 "000"
alignment_part a6_36 a6_35 "000"
alignment_part a6_37 a6_36 "00"
alignment_part a6_38 a6_36 "010"
alignment_part a6_39 a6_38 "00"
alignment_part a6_40 a6_38 "010"
alignment_part a6_41 a6_30 "01"
alignment_part a6_42 a6_1 "010"
alignment_part a6_43 a6_42 "0"
alignment_part a6_44 a6_43 "00"
alignment_part a6_45 a6_44 "000"
alignment_part a6_46 a6_45 "00"
alignment_part a6_47 a6_45 "010"
alignment_part a6_48 a6_47 "000"
alignment_part a6_49 a6_48 "000"
alignment_part a6_50 a6_49 "00"
alignment_part a6_51 a6_49 "010"
alignment_part a6_52 a6_51 "00"
alignment_part a6_53 a6_51 "010"
alignment_part a6_54 a6_43 "01"
alignment_part a6_55 a6_0 "010"
alignment_part a6_56 a6_55 "00"
alignment_part a6_57 a6_56 "00"
alignment_part a6_58 a6_57 "00"
alignment_part a6_59 a6_57 "010"
alignment_part a6_60 a6_59 "00"
alignment_part a6_61 a6_59 "01"
alignment_part a6_62 a6_56 "01"
alignment_part a6_63 a6_55 "01"
alignment_part a6_64 a6_63 "000"
alignment_part a6_65 a6_64 "000"
alignment_part a6_66 a6_65 "000"
alignment_part a6_67 a6_66 "00"
alignment_part a6_68 a6_67 "00"
alignment_part a6_69 a6_68 "00"
alignment_part a6_70 a6_69 "0"
alignment_part a6_71 a6_70 "0"
alignment_part a6_72 a6_71 "00"
alignment_part a6_73 a6_72 "00"
alignment_part a6_74 a6_72 "010"
alignment_part a6_75 a6_74 "00"
alignment_part a6_76 a6_74 "010"
alignment_part a6_77 a6_76 "0"
alignment_part a6_78 a6_77 "0"
alignment_part a6_79 a6_78 "000"
alignment_part a6_80 a6_79 "00"
alignment_part a6_81 a6_80 "000"
alignment_part a6_82 a6_81 "000"
alignment_part a6_83 a6_82 "00"
alignment_part a6_84 a6_82 "010"
alignment_part a6_85 a6_84 "00"
alignment_part a6_86 a6_84 "010"
alignment_part a6_87 a6_79 "010"
alignment_part a6_88 a6_87 "000"
alignment_part a6_89 a6_88 "00"
alignment_part a6_90 a6_88 "010"
alignment_part a6_91 a6_90 "000"
alignment_part a6_92 a6_91 "000"
alignment_part a6_93 a6_92 "00"
alignment_part a6_94 a6_92 "010"
alignment_part a6_95 a6_94 "00"
alignment_part a6_96 a6_94 "010"
alignment_part a6_97 a6_76 "1"
alignment_part a6_98 a6_97 "000"
alignment_part a6_99 a6_98 "00"
alignment_part a6_100 a6_99 "000"
alignment_part a6_101 a6_100 "000"
alignment_part a6_102 a6_101 "00"
alignment_part a6_103 a6_101 "010"
alignment_part a6_104 a6_103 "00"
alignment_part a6_105 a6_103 "010"
alignment_part a6_106 a6_98 "010"
alignment_part a6_107 a6_106 "000"
alignment_part a6_108 a6_107 "00"
alignment_part a6_109 a6_108 "000"
alignment_part a6_110 a6_107 "010"
alignment_part a6_111 a6_110 "000"
alignment_part a6_112 a6_111 "000"
alignment_part a6_113 a6_112 "00"
alignment_part a6_114 a6_112 "010"
alignment_part a6_115 a6_114 "00"
alignment_part a6_116 a6_114 "010"
alignment_part a6_117 a6_71 "01"
alignment_part a6_118 a6_68 "010"
alignment_part a6_119 a6_118 "00"
alignment_part a6_120 a6_119 "0"
alignment_part a6_121 a6_120 "00"
alignment_part a6_122 a6_121 "00"
alignment_part a6_123 a6_121 "010"
alignment_part a6_124 a6_123 "000"
alignment_part a6_125 a6_124 "00"
alignment_part a6_126 a6_125 "000"
alignment_part a6_127 a6_126 "00"
alignment_part a6_128 a6_127 "000"
alignment_part a6_129 a6_126 "010"
alignment_part a6_130 a6_124 "010"
alignment_part a6_131 a6_130 "000"
alignment_part a6_132 a6_131 "000"
alignment_part a6_133 a6_132 "00"
alignment_part a6_134 a6_132 "010"
alignment_part a6_135 a6_134 "00"
alignment_part a6_136 a6_134 "010"
alignment_part a6_137 a6_120 "01"
alignment_part a6_138 a6_118 "010"
alignment_part a6_139 a6_138 "00"
alignment_part a6_140 a6_139 "0"
alignment_part a6_141 a6_140 "0"
alignment_part a6_142 a6_141 "00"
alignment_part a6_143 a6_142 "00"
alignment_part a6_144 a6_142 "010"
alignment_part a6_145 a6_144 "00"
alignment_part a6_146 a6_144 "010"
alignment_part a6_147 a6_146 "000"
alignment_part a6_148 a6_147 "00"
alignment_part a6_149 a6_148 "000"
alignment_part a6_150 a6_149 "000"
alignment_part a6_151 a6_150 "00"
alignment_part a6_152 a6_150 "010"
alignment_part a6_153 a6_152 "00"
alignment_part a6_154 a6_152 "010"
alignment_part a6_155 a6_147 "010"
alignment_part a6_156 a6_155 "000"
alignment_part a6_157 a6_156 "00"
alignment_part a6_158 a6_157 "000"
alignment_part a6_159 a6_158 "00"
alignment_part a6_160 a6_159 "000"
alignment_part a6_161 a6_160 "00"
alignment_part a6_162 a6_161 "000"
alignment_part a6_163 a6_160 "010"
alignment_part a6_164 a6_158 "010"
alignment_part a6_165 a6_156 "010"
alignment_part a6_166 a6_165 "000"
alignment_part a6_167 a6_166 "000"
alignment_part a6_168 a6_167 "00"
alignment_part a6_169 a6_167 "010"
alignment_part a6_170 a6_169 "00"
alignment_part a6_171 a6_169 "010"
alignment_part a6_172 a6_141 "01"
alignment_part a6_173 a6_138 "010"
alignment_part a6_174 a6_173 "0"
alignment_part a6_175 a6_174 "0"
alignment_part a6_176 a6_175 "00"
alignment_part a6_177 a6_176 "00"
alignment_part a6_178 a6_176 "010"
alignment_part a6_179 a6_178 "00"
alignment_part a6_180 a6_178 "010"
alignment_part a6_181 a6_180 "000"
alignment_part a6_182 a6_181 "00"
alignment_part a6_183 a6_182 "000"
alignment_part a6_184 a6_183 "000"
alignment_part a6_185 a6_184 "00"
alignment_part a6_186 a6_184 "010"
alignment_part a6_187 a6_186 "00"
alignment_part a6_188 a6_186 "010"
alignment_part a6_189 a6_181 "010"
alignment_part a6_190 a6_189 "000"
alignment_part a6_191 a6_190 "00"
alignment_part a6_192 a6_191 "000"
alignment_part a6_193 a6_192 "00"
alignment_part a6_194 a6_193 "000"
alignment_part a6_195 a6_194 "00"
alignment_part a6_196 a6_195 "000"
alignment_part a6_197 a6_196 "00"
alignment_part a6_198 a6_197 "000"
alignment_part a6_199 a6_196 "010"
alignment_part a6_200 a6_194 "010"
alignment_part a6_201 a6_192 "010"
alignment_part a6_202 a6_190 "010"
alignment_part a6_203 a6_202 "000"
alignment_part a6_204 a6_203 "000"
alignment_part a6_205 a6_204 "00"
alignment_part a6_206 a6_204 "010"
alignment_part a6_207 a6_206 "00"
alignment_part a6_208 a6_206 "010"
alignment_part a6_209 a6_175 "01"
alignment_part a6_210 a6_67 "010"
alignment_part a6_211 a6_210 "00"
alignment_part a6_212 a6_211 "00"
alignment_part a6_213 a6_212 "0"
alignment_part a6_214 a6_213 "0"
alignment_part a6_215 a6_214 "00"
alignment_part a6_216 a6_215 "00"
alignment_part a6_217 a6_215 "010"
alignment_part a6_218 a6_217 "00"
alignment_part a6_219 a6_217 "010"
alignment_part a6_220 a6_219 "0"
alignment_part a6_221 a6_220 "0"
alignment_part a6_222 a6_221 "000"
alignment_part a6_223 a6_222 "00"
alignment_part a6_224 a6_223 "000"
alignment_part a6_225 a6_224 "000"
alignment_part a6_226 a6_225 "00"
alignment_part a6_227 a6_225 "010"
alignment_part a6_228 a6_227 "00"
alignment_part a6_229 a6_227 "010"
alignment_part a6_230 a6_222 "010"
alignment_part a6_231 a6_230 "000"
alignment_part a6_232 a6_231 "00"
alignment_part a6_233 a6_231 "010"
alignment_part a6_234 a6_233 "000"
alignment_part a6_235 a6_234 "000"
alignment_part a6_236 a6_235 "00"
alignment_part a6_237 a6_235 "010"
alignment_part a6_238 a6_237 "00"
alignment_part a6_239 a6_237 "010"
alignment_part a6_240 a6_219 "1"
alignment_part a6_241 a6_240 "000"
alignment_part a6_242 a6_241 "00"
alignment_part a6_243 a6_242 "000"
alignment_part a6_244 a6_243 "000"
alignment_part a6_245 a6_244 "00"
alignment_part a6_246 a6_244 "010"
alignment_part a6_247 a6_246 "00"
alignment_part a6_248 a6_246 "010"
alignment_part a6_249 a6_241 "010"
alignment_part a6_250 a6_249 "000"
alignment_part a6_251 a6_250 "00"
alignment_part a6_252 a6_251 "000"
alignment_part a6_253 a6_250 "010"
alignment_part a6_254 a6_253 "000"
alignment_part a6_255 a6_254 "000"
alignment_part a6_256 a6_255 "00"
alignment_part a6_257 a6_255 "010"
alignment_part a6_258 a6_257 "00"
alignment_part a6_259 a6_257 "010"
alignment_part a6_260 a6_214 "01"
alignment_part a6_261 a6_211 "010"
alignment_part a6_262 a6_261 "00"
alignment_part a6_263 a6_262 "0"
alignment_part a6_264 a6_263 "00"
alignment_part a6_265 a6_264 "00"
alignment_part a6_266 a6_264 "010"
alignment_part a6_267 a6_266 "000"
alignment_part a6_268 a6_267 "00"
alignment_part a6_269 a6_268 "000"
alignment_part a6_270 a6_269 "00"
alignment_part a6_271 a6_270 "000"
alignment_part a6_272 a6_269 "010"
alignment_part a6_273 a6_267 "010"
alignment_part a6_274 a6_273 "000"
alignment_part a6_275 a6_274 "000"
alignment_part a6_276 a6_275 "00"
alignment_part a6_277 a6_275 "010"
alignment_part a6_278 a6_277 "00"
alignment_part a6_279 a6_277 "010"
alignment_part a6_280 a6_263 "01"
alignment_part a6_281 a6_261 "010"
alignment_part a6_282 a6_281 "00"
alignment_part a6_283 a6_282 "0"
alignment_part a6_284 a6_283 "0"
alignment_part a6_285 a6_284 "00"
alignment_part a6_286 a6_285 "00"
alignment_part a6_287 a6_285 "010"
alignment_part a6_288 a6_287 "00"
alignment_part a6_289 a6_287 "010"
alignment_part a6_290 a6_289 "000"
alignment_part a6_291 a6_290 "00"
alignment_part a6_292 a6_291 "000"
alignment_part a6_293 a6_292 "000"
alignment_part a6_294 a6_293 "00"
alignment_part a6_295 a6_293 "010"
alignment_part a6_296 a6_295 "00"
alignment_part a6_297 a6_295 "010"
alignment_part a6_298 a6_290 "010"
alignment_part a6_299 a6_298 "000"
alignment_part a6_300 a6_299 "00"
alignment_part a6_301 a6_300 "000"
alignment_part a6_302 a6_301 "00"
alignment_part a6_303 a6_302 "000"
alignment_part a6_304 a6_303 "00"
alignment_part a6_305 a6_304 "000"
alignment_part a6_306 a6_303 "010"
alignment_part a6_307 a6_301 "010"
alignment_part a6_308 a6_299 "010"
alignment_part a6_309 a6_308 "000"
alignment_part a6_310 a6_309 "000"
alignment_part a6_311 a6_310 "00"
alignment_part a6_312 a6_310 "010"
alignment_part a6_313 a6_312 "00"
alignment_part a6_314 a6_312 "010"
alignment_part a6_315 a6_284 "01"
alignment_part a6_316 a6_281 "010"
alignment_part a6_317 a6_316 "0"
alignment_part a6_318 a6_317 "0"
alignment_part a6_319 a6_318 "00"
alignment_part a6_320 a6_319 "00"
alignment_part a6_321 a6_319 "010"
alignment_part a6_322 a6_321 "00"
alignment_part a6_323 a6_321 "010"
alignment_part a6_324 a6_323 "000"
alignment_part a6_325 a6_324 "00"
alignment_part a6_326 a6_325 "000"
alignment_part a6_327 a6_326 "000"
alignment_part a6_328 a6_327 "00"
alignment_part a6_329 a6_327 "010"
alignment_part a6_330 a6_329 "00"
alignment_part a6_331 a6_329 "010"
alignment_part a6_332 a6_324 "010"
alignment_part a6_333 a6_332 "000"
alignment_part a6_334 a6_333 "00"
alignment_part a6_335 a6_334 "000"
alignment_part a6_336 a6_335 "00"
alignment_part a6_337 a6_336 "000"
alignment_part a6_338 a6_337 "00"
alignment_part a6_339 a6_338 "000"
alignment_part a6_340 a6_339 "00"
alignment_part a6_341 a6_340 "000"
alignment_part a6_342 a6_339 "010"
alignment_part a6_343 a6_337 "010"
alignment_part a6_344 a6_335 "010"
alignment_part a6_345 a6_333 "010"
alignment_part a6_346 a6_345 "000"
alignment_part a6_347 a6_346 "000"
alignment_part a6_348 a6_347 "00"
alignment_part a6_349 a6_347 "010"
alignment_part a6_350 a6_349 "00"
alignment_part a6_351 a6_349 "010"
alignment_part a6_352 a6_318 "01"
alignment_part a6_353 a6_210 "01"
alignment_part a6_354 a6_66 "010"
alignment_part a6_355 a6_354 "00"
alignment_part a6_356 a6_355 "00"
alignment_part a6_357 a6_356 "00"
alignment_part a6_358 a6_356 "01"
alignment_part a6_359 a6_358 "000"
alignment_part a6_360 a6_359 "00"
alignment_part a6_361 a6_359 "010"
alignment_part a6_362 a6_361 "000"
alignment_part a6_363 a6_362 "00"
alignment_part a6_364 a6_363 "00"
alignment_part a6_365 a6_364 "00"
alignment_part a6_366 a6_365 "00"
alignment_part a6_367 a6_365 "01"
alignment_part a6_368 a6_367 "000"
alignment_part a6_369 a6_368 "00"
alignment_part a6_370 a6_368 "010"
alignment_part a6_371 a6_370 "000"
alignment_part a6_372 a6_371 "000"
alignment_part a6_373 a6_372 "000"
alignment_part a6_374 a6_373 "00"
alignment_part a6_375 a6_373 "010"
alignment_part a6_376 a6_375 "00"
alignment_part a6_377 a6_375 "010"
alignment_part a6_378 a6_364 "010"
alignment_part a6_379 a6_378 "00"
alignment_part a6_380 a6_378 "01"
alignment_part a6_381 a6_380 "000"
alignment_part a6_382 a6_381 "00"
alignment_part a6_383 a6_382 "000"
alignment_part a6_384 a6_383 "00"
alignment_part a6_385 a6_383 "010"
alignment_part a6_386 a6_385 "000"
alignment_part a6_387 a6_386 "000"
alignment_part a6_388 a6_387 "00"
alignment_part a6_389 a6_387 "010"
alignment_part a6_390 a6_389 "00"
alignment_part a6_391 a6_389 "010"
alignment_part a6_392 a6_381 "010"
alignment_part a6_393 a6_392 "00"
alignment_part a6_394 a6_393 "000"
alignment_part a6_395 a6_394 "00"
alignment_part a6_396 a6_394 "010"
alignment_part a6_397 a6_396 "000"
alignment_part a6_398 a6_397 "000"
alignment_part a6_399 a6_398 "00"
alignment_part a6_400 a6_398 "010"
alignment_part a6_401 a6_400 "00"
alignment_part a6_402 a6_400 "010"
alignment_part a6_403 a6_392 "01"
alignment_part a6_404 a6_363 "010"
alignment_part a6_405 a6_404 "0"
alignment_part a6_406 a6_405 "00"
alignment_part a6_407 a6_406 "000"
alignment_part a6_408 a6_407 "00"
alignment_part a6_409 a6_407 "010"
alignment_part a6_410 a6_409 "000"
alignment_part a6_411 a6_410 "000"
alignment_part a6_412 a6_411 "00"
alignment_part a6_413 a6_411 "010"
alignment_part a6_414 a6_413 "00"
alignment_part a6_415 a6_413 "010"
alignment_part a6_416 a6_405 "01"
alignment_part a6_417 a6_362 "010"
alignment_part a6_418 a6_417 "000"
alignment_part a6_419 a6_418 "000"
alignment_part a6_420 a6_419 "00"
alignment_part a6_421 a6_419 "010"
alignment_part a6_422 a6_421 "00"
alignment_part a6_423 a6_421 "010"
alignment_part a6_424 a6_355 "010"
alignment_part a6_425 a6_424 "00"
alignment_part a6_426 a6_425 "00"
alignment_part a6_427 a6_426 "00"
alignment_part a6_428 a6_427 "00"
alignment_part a6_429 a6_427 "01"
alignment_part a6_430 a6_429 "000"
alignment_part a6_431 a6_430 "00"
alignment_part a6_432 a6_430 "010"
alignment_part a6_433 a6_432 "000"
alignment_part a6_434 a6_433 "000"
alignment_part a6_435 a6_434 "000"
alignment_part a6_436 a6_435 "00"
alignment_part a6_437 a6_435 "010"
alignment_part a6_438 a6_437 "00"
alignment_part a6_439 a6_437 "010"
alignment_part a6_440 a6_426 "010"
alignment_part a6_441 a6_440 "00"
alignment_part a6_442 a6_440 "01"
alignment_part a6_443 a6_442 "000"
alignment_part a6_444 a6_443 "00"
alignment_part a6_445 a6_444 "000"
alignment_part a6_446 a6_445 "00"
alignment_part a6_447 a6_445 "010"
alignment_part a6_448 a6_447 "000"
alignment_part a6_449 a6_448 "000"
alignment_part a6_450 a6_449 "00"
alignment_part a6_451 a6_449 "010"
alignment_part a6_452 a6_451 "00"
alignment_part a6_453 a6_451 "010"
alignment_part a6_454 a6_443 "010"
alignment_part a6_455 a6_454 "00"
alignment_part a6_456 a6_455 "000"
alignment_part a6_457 a6_456 "00"
alignment_part a6_458 a6_456 "010"
alignment_part a6_459 a6_458 "000"
alignment_part a6_460 a6_459 "000"
alignment_part a6_461 a6_460 "00"
alignment_part a6_462 a6_460 "010"
alignment_part a6_463 a6_462 "00"
alignment_part a6_464 a6_462 "010"
alignment_part a6_465 a6_454 "01"
alignment_part a6_466 a6_425 "010"
alignment_part a6_467 a6_466 "0"
alignment_part a6_468 a6_467 "00"
alignment_part a6_469 a6_468 "000"
alignment_part a6_470 a6_469 "00"
alignment_part a6_471 a6_469 "010"
alignment_part a6_472 a6_471 "000"
alignment_part a6_473 a6_472 "000"
alignment_part a6_474 a6_473 "00"
alignment_part a6_475 a6_473 "010"
alignment_part a6_476 a6_475 "00"
alignment_part a6_477 a6_475 "010"
alignment_part a6_478 a6_467 "01"
alignment_part a6_479 a6_424 "01"
alignment_part a6_480 a6_479 "00"
alignment_part a6_481 a6_480 "0"
alignment_part a6_482 a6_481 "0"
alignment_part a6_483 a6_482 "00"
alignment_part a6_484 a6_483 "00"
alignment_part a6_485 a6_483 "010"
alignment_part a6_486 a6_485 "00"
alignment_part a6_487 a6_485 "010"
alignment_part a6_488 a6_487 "000"
alignment_part a6_489 a6_488 "00"
alignment_part a6_490 a6_489 "000"
alignment_part a6_491 a6_490 "000"
alignment_part a6_492 a6_491 "00"
alignment_part a6_493 a6_491 "010"
alignment_part a6_494 a6_493 "00"
alignment_part a6_495 a6_493 "010"
alignment_part a6_496 a6_488 "010"
alignment_part a6_497 a6_496 "000"
alignment_part a6_498 a6_497 "00"
alignment_part a6_499 a6_497 "010"
alignment_part a6_500 a6_499 "000"
alignment_part a6_501 a6_500 "000"
alignment_part a6_502 a6_501 "00"
alignment_part a6_503 a6_501 "010"
alignment_part a6_504 a6_503 "00"
alignment_part a6_505 a6_503 "010"
alignment_part a6_506 a6_482 "01"
alignment_part a6_507 a6_506 "000"
alignment_part a6_508 a6_507 "000"
alignment_part a6_509 a6_508 "00"
alignment_part a6_510 a6_508 "010"
alignment_part a6_511 a6_510 "000"
alignment_part a6_512 a6_511 "000"
alignment_part a6_513 a6_512 "00"
alignment_part a6_514 a6_512 "010"
alignment_part a6_515 a6_514 "00"
alignment_part a6_516 a6_514 "010"
alignment_part a6_517 a6_506 "001"
alignment_part a6_518 a6_517 "000"
alignment_part a6_519 a6_518 "000"
alignment_part a6_520 a6_519 "00"
alignment_part a6_521 a6_520 "000"
alignment_part a6_522 a6_521 "00"
alignment_part a6_523 a6_521 "010"
alignment_part a6_524 a6_523 "000"
alignment_part a6_525 a6_524 "000"
alignment_part a6_526 a6_525 "00"
alignment_part a6_527 a6_525 "010"
alignment_part a6_528 a6_527 "00"
alignment_part a6_529 a6_527 "010"
alignment_part a6_530 a6_519 "010"
alignment_part a6_531 a6_530 "00"
alignment_part a6_532 a6_531 "000"
alignment_part a6_533 a6_532 "00"
alignment_part a6_534 a6_532 "010"
alignment_part a6_535 a6_534 "000"
alignment_part a6_536 a6_535 "000"
alignment_part a6_537 a6_536 "00"
alignment_part a6_538 a6_536 "010"
alignment_part a6_539 a6_538 "00"
alignment_part a6_540 a6_538 "010"
alignment_part a6_541 a6_530 "010"
alignment_part a6_542 a6_479 "010"
alignment_part a6_543 a6_542 "00"
alignment_part a6_544 a6_543 "0"
alignment_part a6_545 a6_544 "0"
alignment_part a6_546 a6_545 "00"
alignment_part a6_547 a6_546 "00"
alignment_part a6_548 a6_546 "010"
alignment_part a6_549 a6_548 "00"
alignment_part a6_550 a6_548 "010"
alignment_part a6_551 a6_550 "000"
alignment_part a6_552 a6_551 "00"
alignment_part a6_553 a6_552 "000"
alignment_part a6_554 a6_553 "000"
alignment_part a6_555 a6_554 "00"
alignment_part a6_556 a6_554 "010"
alignment_part a6_557 a6_556 "00"
alignment_part a6_558 a6_556 "010"
alignment_part a6_559 a6_551 "010"
alignment_part a6_560 a6_559 "000"
alignment_part a6_561 a6_560 "00"
alignment_part a6_562 a6_561 "000"
alignment_part a6_563 a6_560 "010"
alignment_part a6_564 a6_563 "000"
alignment_part a6_565 a6_564 "000"
alignment_part a6_566 a6_565 "00"
alignment_part a6_567 a6_565 "010"
alignment_part a6_568 a6_567 "00"
alignment_part a6_569 a6_567 "010"
alignment_part a6_570 a6_545 "01"
alignment_part a6_571 a6_570 "000"
alignment_part a6_572 a6_571 "000"
alignment_part a6_573 a6_572 "00"
alignment_part a6_574 a6_572 "010"
alignment_part a6_575 a6_574 "000"
alignment_part a6_576 a6_575 "000"
alignment_part a6_577 a6_576 "00"
alignment_part a6_578 a6_576 "010"
alignment_part a6_579 a6_578 "00"
alignment_part a6_580 a6_578 "010"
alignment_part a6_581 a6_570 "001"
alignment_part a6_582 a6_581 "000"
alignment_part a6_583 a6_582 "000"
alignment_part a6_584 a6_583 "00"
alignment_part a6_585 a6_584 "000"
alignment_part a6_586 a6_585 "00"
alignment_part a6_587 a6_585 "010"
alignment_part a6_588 a6_587 "000"
alignment_part a6_589 a6_588 "000"
alignment_part a6_590 a6_589 "00"
alignment_part a6_591 a6_589 "010"
alignment_part a6_592 a6_591 "00"
alignment_part a6_593 a6_591 "010"
alignment_part a6_594 a6_583 "010"
alignment_part a6_595 a6_594 "00"
alignment_part a6_596 a6_595 "000"
alignment_part a6_597 a6_596 "00"
alignment_part a6_598 a6_596 "010"
alignment_part a6_599 a6_598 "000"
alignment_part a6_600 a6_599 "000"
alignment_part a6_601 a6_600 "00"
alignment_part a6_602 a6_600 "010"
alignment_part a6_603 a6_602 "00"
alignment_part a6_604 a6_602 "010"
alignment_part a6_605 a6_594 "010"
alignment_part a6_606 a6_542 "010"
alignment_part a6_607 a6_606 "00"
alignment_part a6_608 a6_607 "0"
alignment_part a6_609 a6_608 "00"
alignment_part a6_610 a6_609 "00"
alignment_part a6_611 a6_609 "010"
alignment_part a6_612 a6_611 "000"
alignment_part a6_613 a6_612 "00"
alignment_part a6_614 a6_613 "000"
alignment_part a6_615 a6_614 "00"
alignment_part a6_616 a6_615 "000"
alignment_part a6_617 a6_614 "010"
alignment_part a6_618 a6_612 "010"
alignment_part a6_619 a6_618 "000"
alignment_part a6_620 a6_619 "000"
alignment_part a6_621 a6_620 "00"
alignment_part a6_622 a6_620 "010"
alignment_part a6_623 a6_622 "00"
alignment_part a6_624 a6_622 "010"
alignment_part a6_625 a6_608 "01"
alignment_part a6_626 a6_625 "000"
alignment_part a6_627 a6_626 "000"
alignment_part a6_628 a6_627 "00"
alignment_part a6_629 a6_627 "010"
alignment_part a6_630 a6_629 "000"
alignment_part a6_631 a6_630 "000"
alignment_part a6_632 a6_631 "00"
alignment_part a6_633 a6_631 "010"
alignment_part a6_634 a6_633 "00"
alignment_part a6_635 a6_633 "010"
alignment_part a6_636 a6_625 "001"
alignment_part a6_637 a6_636 "0"
alignment_part a6_638 a6_637 "000"
alignment_part a6_639 a6_638 "00"
alignment_part a6_640 a6_638 "010"
alignment_part a6_641 a6_640 "000"
alignment_part a6_642 a6_641 "000"
alignment_part a6_643 a6_642 "00"
alignment_part a6_644 a6_642 "010"
alignment_part a6_645 a6_644 "00"
alignment_part a6_646 a6_644 "010"
alignment_part a6_647 a6_606 "010"
alignment_part a6_648 a6_647 "00"
alignment_part a6_649 a6_648 "0"
alignment_part a6_650 a6_649 "0"
alignment_part a6_651 a6_650 "00"
alignment_part a6_652 a6_651 "00"
alignment_part a6_653 a6_651 "010"
alignment_part a6_654 a6_653 "00"
alignment_part a6_655 a6_653 "010"
alignment_part a6_656 a6_655 "000"
alignment_part a6_657 a6_656 "00"
alignment_part a6_658 a6_657 "000"
alignment_part a6_659 a6_658 "000"
alignment_part a6_660 a6_659 "00"
alignment_part a6_661 a6_659 "010"
alignment_part a6_662 a6_661 "00"
alignment_part a6_663 a6_661 "010"
alignment_part a6_664 a6_656 "010"
alignment_part a6_665 a6_664 "000"
alignment_part a6_666 a6_665 "00"
alignment_part a6_667 a6_666 "000"
alignment_part a6_668 a6_667 "00"
alignment_part a6_669 a6_668 "000"
alignment_part a6_670 a6_669 "00"
alignment_part a6_671 a6_670 "000"
alignment_part a6_672 a6_669 "010"
alignment_part a6_673 a6_667 "010"
alignment_part a6_674 a6_665 "010"
alignment_part a6_675 a6_674 "000"
alignment_part a6_676 a6_675 "000"
alignment_part a6_677 a6_676 "00"
alignment_part a6_678 a6_676 "010"
alignment_part a6_679 a6_678 "00"
alignment_part a6_680 a6_678 "010"
alignment_part a6_681 a6_650 "01"
alignment_part a6_682 a6_681 "000"
alignment_part a6_683 a6_682 "000"
alignment_part a6_684 a6_683 "00"
alignment_part a6_685 a6_683 "010"
alignment_part a6_686 a6_685 "000"
alignment_part a6_687 a6_686 "000"
alignment_part a6_688 a6_687 "00"
alignment_part a6_689 a6_687 "010"
alignment_part a6_690 a6_689 "00"
alignment_part a6_691 a6_689 "010"
alignment_part a6_692 a6_681 "001"
alignment_part a6_693 a6_692 "0"
alignment_part a6_694 a6_693 "000"
alignment_part a6_695 a6_694 "00"
alignment_part a6_696 a6_694 "010"
alignment_part a6_697 a6_696 "000"
alignment_part a6_698 a6_697 "000"
alignment_part a6_699 a6_698 "00"
alignment_part a6_700 a6_698 "010"
alignment_part a6_701 a6_700 "00"
alignment_part a6_702 a6_700 "010"
alignment_part a6_703 a6_692 "1"
alignment_part a6_704 a6_703 "000"
alignment_part a6_705 a6_704 "00"
alignment_part a6_706 a6_704 "010"
alignment_part a6_707 a6_706 "000"
alignment_part a6_708 a6_707 "000"
alignment_part a6_709 a6_708 "00"
alignment_part a6_710 a6_708 "010"
alignment_part a6_711 a6_710 "00"
alignment_part a6_712 a6_710 "010"
alignment_part a6_713 a6_647 "010"
alignment_part a6_714 a6_713 "0"
alignment_part a6_715 a6_714 "0"
alignment_part a6_716 a6_715 "00"
alignment_part a6_717 a6_716 "00"
alignment_part a6_718 a6_716 "010"
alignment_part a6_719 a6_718 "00"
alignment_part a6_720 a6_718 "010"
alignment_part a6_721 a6_720 "000"
alignment_part a6_722 a6_721 "00"
alignment_part a6_723 a6_722 "000"
alignment_part a6_724 a6_723 "000"
alignment_part a6_725 a6_724 "00"
alignment_part a6_726 a6_724 "010"
alignment_part a6_727 a6_726 "00"
alignment_part a6_728 a6_726 "010"
alignment_part a6_729 a6_721 "010"
alignment_part a6_730 a6_729 "000"
alignment_part a6_731 a6_730 "00"
alignment_part a6_732 a6_731 "000"
alignment_part a6_733 a6_732 "00"
alignment_part a6_734 a6_733 "000"
alignment_part a6_735 a6_734 "00"
alignment_part a6_736 a6_735 "000"
alignment_part a6_737 a6_736 "00"
alignment_part a6_738 a6_737 "000"
alignment_part a6_739 a6_736 "010"
alignment_part a6_740 a6_734 "010"
alignment_part a6_741 a6_732 "010"
alignment_part a6_742 a6_730 "010"
alignment_part a6_743 a6_742 "000"
alignment_part a6_744 a6_743 "000"
alignment_part a6_745 a6_744 "00"
alignment_part a6_746 a6_744 "010"
alignment_part a6_747 a6_746 "00"
alignment_part a6_748 a6_746 "010"
alignment_part a6_749 a6_715 "01"
alignment_part a6_750 a6_749 "000"
alignment_part a6_751 a6_750 "000"
alignment_part a6_752 a6_751 "00"
alignment_part a6_753 a6_751 "010"
alignment_part a6_754 a6_753 "000"
alignment_part a6_755 a6_754 "000"
alignment_part a6_756 a6_755 "00"
alignment_part a6_757 a6_755 "010"
alignment_part a6_758 a6_757 "00"
alignment_part a6_759 a6_757 "010"
alignment_part a6_760 a6_749 "001"
alignment_part a6_761 a6_760 "00"
alignment_part a6_762 a6_761 "00"
alignment_part a6_763 a6_762 "00"
alignment_part a6_764 a6_763 "00"
alignment_part a6_765 a6_764 "00"
alignment_part a6_766 a6_764 "01"
alignment_part a6_767 a6_766 "000"
alignment_part a6_768 a6_767 "00"
alignment_part a6_769 a6_767 "010"
alignment_part a6_770 a6_769 "000"
alignment_part a6_771 a6_770 "000"
alignment_part a6_772 a6_771 "000"
alignment_part a6_773 a6_772 "00"
alignment_part a6_774 a6_772 "010"
alignment_part a6_775 a6_774 "00"
alignment_part a6_776 a6_774 "010"
alignment_part a6_777 a6_763 "010"
alignment_part a6_778 a6_777 "00"
alignment_part a6_779 a6_777 "01"
alignment_part a6_780 a6_779 "000"
alignment_part a6_781 a6_780 "00"
alignment_part a6_782 a6_781 "000"
alignment_part a6_783 a6_782 "00"
alignment_part a6_784 a6_782 "010"
alignment_part a6_785 a6_784 "000"
alignment_part a6_786 a6_785 "000"
alignment_part a6_787 a6_786 "00"
alignment_part a6_788 a6_786 "010"
alignment_part a6_789 a6_788 "00"
alignment_part a6_790 a6_788 "010"
alignment_part a6_791 a6_780 "010"
alignment_part a6_792 a6_791 "00"
alignment_part a6_793 a6_792 "000"
alignment_part a6_794 a6_793 "00"
alignment_part a6_795 a6_793 "010"
alignment_part a6_796 a6_795 "000"
alignment_part a6_797 a6_796 "000"
alignment_part a6_798 a6_797 "00"
alignment_part a6_799 a6_797 "010"
alignment_part a6_800 a6_799 "00"
alignment_part a6_801 a6_799 "010"
alignment_part a6_802 a6_791 "01"
alignment_part a6_803 a6_762 "010"
alignment_part a6_804 a6_803 "0"
alignment_part a6_805 a6_804 "00"
alignment_part a6_806 a6_805 "000"
alignment_part a6_807 a6_806 "00"
alignment_part a6_808 a6_806 "010"
alignment_part a6_809 a6_808 "000"
alignment_part a6_810 a6_809 "000"
alignment_part a6_811 a6_810 "00"
alignment_part a6_812 a6_810 "010"
alignment_part a6_813 a6_812 "00"
alignment_part a6_814 a6_812 "010"
alignment_part a6_815 a6_804 "01"
alignment_part a6_816 a6_761 "010"
alignment_part a6_817 a6_816 "0"
alignment_part a6_818 a6_817 "00"
alignment_part a6_819 a6_818 "00"
alignment_part a6_820 a6_818 "010"
alignment_part a6_821 a6_820 "000"
alignment_part a6_822 a6_821 "00"
alignment_part a6_823 a6_821 "010"
alignment_part a6_824 a6_823 "000"
alignment_part a6_825 a6_824 "000"
alignment_part a6_826 a6_825 "00"
alignment_part a6_827 a6_825 "010"
alignment_part a6_828 a6_827 "00"
alignment_part a6_829 a6_827 "010"
alignment_part a6_830 a6_817 "01"
alignment_part a6_831 a6_830 "000"
alignment_part a6_832 a6_831 "00"
alignment_part a6_833 a6_831 "010"
alignment_part a6_834 a6_833 "000"
alignment_part a6_835 a6_834 "000"
alignment_part a6_836 a6_835 "00"
alignment_part a6_837 a6_835 "010"
alignment_part a6_838 a6_837 "00"
alignment_part a6_839 a6_837 "010"
alignment_part a6_840 a6_760 "01"
alignment_part a6_841 a6_840 "000"
alignment_part a6_842 a6_841 "00"
alignment_part a6_843 a6_841 "010"
alignment_part a6_844 a6_843 "000"
alignment_part a6_845 a6_844 "000"
alignment_part a6_846 a6_845 "00"
alignment_part a6_847 a6_845 "010"
alignment_part a6_848 a6_847 "00"
alignment_part a6_849 a6_847 "010"
alignment_part a6_850 a6_354 "010"
alignment_part a6_851 a6_850 "00"
alignment_part a6_852 a6_851 "00"
alignment_part a6_853 a6_852 "00"
alignment_part a6_854 a6_852 "01"
alignment_part a6_855 a6_854 "000"
alignment_part a6_856 a6_855 "00"
alignment_part a6_857 a6_855 "010"
alignment_part a6_858 a6_857 "000"
alignment_part a6_859 a6_858 "00"
alignment_part a6_860 a6_859 "00"
alignment_part a6_861 a6_860 "00"
alignment_part a6_862 a6_861 "00"
alignment_part a6_863 a6_861 "01"
alignment_part a6_864 a6_863 "000"
alignment_part a6_865 a6_864 "00"
alignment_part a6_866 a6_864 "010"
alignment_part a6_867 a6_866 "000"
alignment_part a6_868 a6_867 "000"
alignment_part a6_869 a6_868 "000"
alignment_part a6_870 a6_869 "00"
alignment_part a6_871 a6_869 "010"
alignment_part a6_872 a6_871 "00"
alignment_part a6_873 a6_871 "010"
alignment_part a6_874 a6_860 "010"
alignment_part a6_875 a6_874 "00"
alignment_part a6_876 a6_874 "01"
alignment_part a6_877 a6_876 "000"
alignment_part a6_878 a6_877 "00"
alignment_part a6_879 a6_878 "000"
alignment_part a6_880 a6_879 "00"
alignment_part a6_881 a6_879 "010"
alignment_part a6_882 a6_881 "000"
alignment_part a6_883 a6_882 "000"
alignment_part a6_884 a6_883 "00"
alignment_part a6_885 a6_883 "010"
alignment_part a6_886 a6_885 "00"
alignment_part a6_887 a6_885 "010"
alignment_part a6_888 a6_877 "010"
alignment_part a6_889 a6_888 "00"
alignment_part a6_890 a6_889 "000"
alignment_part a6_891 a6_890 "00"
alignment_part a6_892 a6_890 "010"
alignment_part a6_893 a6_892 "000"
alignment_part a6_894 a6_893 "000"
alignment_part a6_895 a6_894 "00"
alignment_part a6_896 a6_894 "010"
alignment_part a6_897 a6_896 "00"
alignment_part a6_898 a6_896 "010"
alignment_part a6_899 a6_888 "01"
alignment_part a6_900 a6_859 "010"
alignment_part a6_901 a6_900 "0"
alignment_part a6_902 a6_901 "00"
alignment_part a6_903 a6_902 "000"
alignment_part a6_904 a6_903 "00"
alignment_part a6_905 a6_903 "010"
alignment_part a6_906 a6_905 "000"
alignment_part a6_907 a6_906 "000"
alignment_part a6_908 a6_907 "00"
alignment_part a6_909 a6_907 "010"
alignment_part a6_910 a6_909 "00"
alignment_part a6_911 a6_909 "010"
alignment_part a6_912 a6_901 "01"
alignment_part a6_913 a6_858 "010"
alignment_part a6_914 a6_913 "000"
alignment_part a6_915 a6_914 "000"
alignment_part a6_916 a6_915 "00"
alignment_part a6_917 a6_915 "010"
alignment_part a6_918 a6_917 "00"
alignment_part a6_919 a6_917 "010"
alignment_part a6_920 a6_851 "010"
alignment_part a6_921 a6_920 "00"
alignment_part a6_922 a6_921 "00"
alignment_part a6_923 a6_922 "00"
alignment_part a6_924 a6_923 "00"
alignment_part a6_925 a6_923 "01"
alignment_part a6_926 a6_925 "000"
alignment_part a6_927 a6_926 "00"
alignment_part a6_928 a6_926 "010"
alignment_part a6_929 a6_928 "000"
alignment_part a6_930 a6_929 "000"
alignment_part a6_931 a6_930 "000"
alignment_part a6_932 a6_931 "00"
alignment_part a6_933 a6_931 "010"
alignment_part a6_934 a6_933 "00"
alignment_part a6_935 a6_933 "010"
alignment_part a6_936 a6_922 "010"
alignment_part a6_937 a6_936 "00"
alignment_part a6_938 a6_936 "01"
alignment_part a6_939 a6_938 "000"
alignment_part a6_940 a6_939 "00"
alignment_part a6_941 a6_940 "000"
alignment_part a6_942 a6_941 "00"
alignment_part a6_943 a6_941 "010"
alignment_part a6_944 a6_943 "000"
alignment_part a6_945 a6_944 "000"
alignment_part a6_946 a6_945 "00"
alignment_part a6_947 a6_945 "010"
alignment_part a6_948 a6_947 "00"
alignment_part a6_949 a6_947 "010"
alignment_part a6_950 a6_939 "010"
alignment_part a6_951 a6_950 "00"
alignment_part a6_952 a6_951 "000"
alignment_part a6_953 a6_952 "00"
alignment_part a6_954 a6_952 "010"
alignment_part a6_955 a6_954 "000"
alignment_part a6_956 a6_955 "000"
alignment_part a6_957 a6_956 "00"
alignment_part a6_958 a6_956 "010"
alignment_part a6_959 a6_958 "00"
alignment_part a6_960 a6_958 "010"
alignment_part a6_961 a6_950 "01"
alignment_part a6_962 a6_921 "010"
alignment_part a6_963 a6_962 "0"
alignment_part a6_964 a6_963 "00"
alignment_part a6_965 a6_964 "000"
alignment_part a6_966 a6_965 "00"
alignment_part a6_967 a6_965 "010"
alignment_part a6_968 a6_967 "000"
alignment_part a6_969 a6_968 "000"
alignment_part a6_970 a6_969 "00"
alignment_part a6_971 a6_969 "010"
alignment_part a6_972 a6_971 "00"
alignment_part a6_973 a6_971 "010"
alignment_part a6_974 a6_963 "01"
alignment_part a6_975 a6_920 "01"
alignment_part a6_976 a6_975 "00"
alignment_part a6_977 a6_976 "0"
alignment_part a6_978 a6_977 "0"
alignment_part a6_979 a6_978 "00"
alignment_part a6_980 a6_979 "00"
alignment_part a6_981 a6_979 "010"
alignment_part a6_982 a6_981 "00"
alignment_part a6_983 a6_981 "010"
alignment_part a6_984 a6_983 "000"
alignment_part a6_985 a6_984 "00"
alignment_part a6_986 a6_985 "000"
alignment_part a6_987 a6_986 "000"
alignment_part a6_988 a6_987 "00"
alignment_part a6_989 a6_987 "010"
alignment_part a6_990 a6_989 "00"
alignment_part a6_991 a6_989 "010"
alignment_part a6_992 a6_984 "010"
alignment_part a6_993 a6_992 "000"
alignment_part a6_994 a6_993 "00"
alignment_part a6_995 a6_993 "010"
alignment_part a6_996 a6_995 "000"
alignment_part a6_997 a6_996 "000"
alignment_part a6_998 a6_997 "00"
alignment_part a6_999 a6_997 "010"
alignment_part a6_1000 a6_999 "00"
alignment_part a6_1001 a6_999 "010"
alignment_part a6_1002 a6_978 "01"
alignment_part a6_1003 a6_1002 "000"
alignment_part a6_1004 a6_1003 "000"
alignment_part a6_1005 a6_1004 "00"
alignment_part a6_1006 a6_1004 "010"
alignment_part a6_1007 a6_1006 "000"
alignment_part a6_1008 a6_1007 "000"
alignment_part a6_1009 a6_1008 "00"
alignment_part a6_1010 a6_1008 "010"
alignment_part a6_1011 a6_1010 "00"
alignment_part a6_1012 a6_1010 "010"
alignment_part a6_1013 a6_1002 "001"
alignment_part a6_1014 a6_1013 "000"
alignment_part a6_1015 a6_1014 "000"
alignment_part a6_1016 a6_1015 "00"
alignment_part a6_1017 a6_1016 "000"
alignment_part a6_1018 a6_1017 "00"
alignment_part a6_1019 a6_1017 "010"
alignment_part a6_1020 a6_1019 "000"
alignment_part a6_1021 a6_1020 "000"
alignment_part a6_1022 a6_1021 "00"
alignment_part a6_1023 a6_1021 "010"
alignment_part a6_1024 a6_1023 "00"
alignment_part a6_1025 a6_1023 "010"
alignment_part a6_1026 a6_1015 "010"
alignment_part a6_1027 a6_1026 "00"
alignment_part a6_1028 a6_1027 "000"
alignment_part a6_1029 a6_1028 "00"
alignment_part a6_1030 a6_1028 "010"
alignment_part a6_1031 a6_1030 "000"
alignment_part a6_1032 a6_1031 "000"
alignment_part a6_1033 a6_1032 "00"
alignment_part a6_1034 a6_1032 "010"
alignment_part a6_1035 a6_1034 "00"
alignment_part a6_1036 a6_1034 "010"
alignment_part a6_1037 a6_1026 "010"
alignment_part a6_1038 a6_975 "010"
alignment_part a6_1039 a6_1038 "00"
alignment_part a6_1040 a6_1039 "0"
alignment_part a6_1041 a6_1040 "0"
alignment_part a6_1042 a6_1041 "00"
alignment_part a6_1043 a6_1042 "00"
alignment_part a6_1044 a6_1042 "010"
alignment_part a6_1045 a6_1044 "00"
alignment_part a6_1046 a6_1044 "010"
alignment_part a6_1047 a6_1046 "000"
alignment_part a6_1048 a6_1047 "00"
alignment_part a6_1049 a6_1048 "000"
alignment_part a6_1050 a6_1049 "000"
alignment_part a6_1051 a6_1050 "00"
alignment_part a6_1052 a6_1050 "010"
alignment_part a6_1053 a6_1052 "00"
alignment_part a6_1054 a6_1052 "010"
alignment_part a6_1055 a6_1047 "010"
alignment_part a6_1056 a6_1055 "000"
alignment_part a6_1057 a6_1056 "00"
alignment_part a6_1058 a6_1057 "000"
alignment_part a6_1059 a6_1056 "010"
alignment_part a6_1060 a6_1059 "000"
alignment_part a6_1061 a6_1060 "000"
alignment_part a6_1062 a6_1061 "00"
alignment_part a6_1063 a6_1061 "010"
alignment_part a6_1064 a6_1063 "00"
alignment_part a6_1065 a6_1063 "010"
alignment_part a6_1066 a6_1041 "01"
alignment_part a6_1067 a6_1066 "000"
alignment_part a6_1068 a6_1067 "000"
alignment_part a6_1069 a6_1068 "00"
alignment_part a6_1070 a6_1068 "010"
alignment_part a6_1071 a6_1070 "000"
alignment_part a6_1072 a6_1071 "000"
alignment_part a6_1073 a6_1072 "00"
alignment_part a6_1074 a6_1072 "010"
alignment_part a6_1075 a6_1074 "00"
alignment_part a6_1076 a6_1074 "010"
alignment_part a6_1077 a6_1066 "001"
alignment_part a6_1078 a6_1077 "000"
alignment_part a6_1079 a6_1078 "000"
alignment_part a6_1080 a6_1079 "00"
alignment_part a6_1081 a6_1080 "000"
alignment_part a6_1082 a6_1081 "00"
alignment_part a6_1083 a6_1081 "010"
alignment_part a6_1084 a6_1083 "000"
alignment_part a6_1085 a6_1084 "000"
alignment_part a6_1086 a6_1085 "00"
alignment_part a6_1087 a6_1085 "010"
alignment_part a6_1088 a6_1087 "00"
alignment_part a6_1089 a6_1087 "010"
alignment_part a6_1090 a6_1079 "010"
alignment_part a6_1091 a6_1090 "00"
alignment_part a6_1092 a6_1091 "000"
alignment_part a6_1093 a6_1092 "00"
alignment_part a6_1094 a6_1092 "010"
alignment_part a6_1095 a6_1094 "000"
alignment_part a6_1096 a6_1095 "000"
alignment_part a6_1097 a6_1096 "00"
alignment_part a6_1098 a6_1096 "010"
alignment_part a6_1099 a6_1098 "00"
alignment_part a6_1100 a6_1098 "010"
alignment_part a6_1101 a6_1090 "010"
alignment_part a6_1102 a6_1038 "010"
alignment_part a6_1103 a6_1102 "00"
alignment_part a6_1104 a6_1103 "0"
alignment_part a6_1105 a6_1104 "00"
alignment_part a6_1106 a6_1105 "00"
alignment_part a6_1107 a6_1105 "010"
alignment_part a6_1108 a6_1107 "000"
alignment_part a6_1109 a6_1108 "00"
alignment_part a6_1110 a6_1109 "000"
alignment_part a6_1111 a6_1110 "00"
alignment_part a6_1112 a6_1111 "000"
alignment_part a6_1113 a6_1110 "010"
alignment_part a6_1114 a6_1108 "010"
alignment_part a6_1115 a6_1114 "000"
alignment_part a6_1116 a6_1115 "000"
alignment_part a6_1117 a6_1116 "00"
alignment_part a6_1118 a6_1116 "010"
alignment_part a6_1119 a6_1118 "00"
alignment_part a6_1120 a6_1118 "010"
alignment_part a6_1121 a6_1104 "01"
alignment_part a6_1122 a6_1121 "000"
alignment_part a6_1123 a6_1122 "000"
alignment_part a6_1124 a6_1123 "00"
alignment_part a6_1125 a6_1123 "010"
alignment_part a6_1126 a6_1125 "000"
alignment_part a6_1127 a6_1126 "000"
alignment_part a6_1128 a6_1127 "00"
alignment_part a6_1129 a6_1127 "010"
alignment_part a6_1130 a6_1129 "00"
alignment_part a6_1131 a6_1129 "010"
alignment_part a6_1132 a6_1121 "001"
alignment_part a6_1133 a6_1132 "0"
alignment_part a6_1134 a6_1133 "000"
alignment_part a6_1135 a6_1134 "00"
alignment_part a6_1136 a6_1134 "010"
alignment_part a6_1137 a6_1136 "000"
alignment_part a6_1138 a6_1137 "000"
alignment_part a6_1139 a6_1138 "00"
alignment_part a6_1140 a6_1138 "010"
alignment_part a6_1141 a6_1140 "00"
alignment_part a6_1142 a6_1140 "010"
alignment_part a6_1143 a6_1102 "010"
alignment_part a6_1144 a6_1143 "00"
alignment_part a6_1145 a6_1144 "0"
alignment_part a6_1146 a6_1145 "0"
alignment_part a6_1147 a6_1146 "00"
alignment_part a6_1148 a6_1147 "00"
alignment_part a6_1149 a6_1147 "010"
alignment_part a6_1150 a6_1149 "00"
alignment_part a6_1151 a6_1149 "010"
alignment_part a6_1152 a6_1151 "000"
alignment_part a6_1153 a6_1152 "00"
alignment_part a6_1154 a6_1153 "000"
alignment_part a6_1155 a6_1154 "000"
alignment_part a6_1156 a6_1155 "00"
alignment_part a6_1157 a6_1155 "010"
alignment_part a6_1158 a6_1157 "00"
alignment_part a6_1159 a6_1157 "010"
alignment_part a6_1160 a6_1152 "010"
alignment_part a6_1161 a6_1160 "000"
alignment_part a6_1162 a6_1161 "00"
alignment_part a6_1163 a6_1162 "000"
alignment_part a6_1164 a6_1163 "00"
alignment_part a6_1165 a6_1164 "000"
alignment_part a6_1166 a6_1165 "00"
alignment_part a6_1167 a6_1166 "000"
alignment_part a6_1168 a6_1165 "010"
alignment_part a6_1169 a6_1163 "010"
alignment_part a6_1170 a6_1161 "010"
alignment_part a6_1171 a6_1170 "000"
alignment_part a6_1172 a6_1171 "000"
alignment_part a6_1173 a6_1172 "00"
alignment_part a6_1174 a6_1172 "010"
alignment_part a6_1175 a6_1174 "00"
alignment_part a6_1176 a6_1174 "010"
alignment_part a6_1177 a6_1146 "01"
alignment_part a6_1178 a6_1177 "000"
alignment_part a6_1179 a6_1178 "000"
alignment_part a6_1180 a6_1179 "00"
alignment_part a6_1181 a6_1179 "010"
alignment_part a6_1182 a6_1181 "000"
alignment_part a6_1183 a6_1182 "000"
alignment_part a6_1184 a6_1183 "00"
alignment_part a6_1185 a6_1183 "010"
alignment_part a6_1186 a6_1185 "00"
alignment_part a6_1187 a6_1185 "010"
alignment_part a6_1188 a6_1177 "001"
alignment_part a6_1189 a6_1188 "0"
alignment_part a6_1190 a6_1189 "000"
alignment_part a6_1191 a6_1190 "00"
alignment_part a6_1192 a6_1190 "010"
alignment_part a6_1193 a6_1192 "000"
alignment_part a6_1194 a6_1193 "000"
alignment_part a6_1195 a6_1194 "00"
alignment_part a6_1196 a6_1194 "010"
alignment_part a6_1197 a6_1196 "00"
alignment_part a6_1198 a6_1196 "010"
alignment_part a6_1199 a6_1188 "1"
alignment_part a6_1200 a6_1199 "000"
alignment_part a6_1201 a6_1200 "00"
alignment_part a6_1202 a6_1200 "010"
alignment_part a6_1203 a6_1202 "000"
alignment_part a6_1204 a6_1203 "000"
alignment_part a6_1205 a6_1204 "00"
alignment_part a6_1206 a6_1204 "010"
alignment_part a6_1207 a6_1206 "00"
alignment_part a6_1208 a6_1206 "010"
alignment_part a6_1209 a6_1143 "010"
alignment_part a6_1210 a6_1209 "0"
alignment_part a6_1211 a6_1210 "0"
alignment_part a6_1212 a6_1211 "00"
alignment_part a6_1213 a6_1212 "00"
alignment_part a6_1214 a6_1212 "010"
alignment_part a6_1215 a6_1214 "00"
alignment_part a6_1216 a6_1214 "010"
alignment_part a6_1217 a6_1216 "000"
alignment_part a6_1218 a6_1217 "00"
alignment_part a6_1219 a6_1218 "000"
alignment_part a6_1220 a6_1219 "000"
alignment_part a6_1221 a6_1220 "00"
alignment_part a6_1222 a6_1220 "010"
alignment_part a6_1223 a6_1222 "00"
alignment_part a6_1224 a6_1222 "010"
alignment_part a6_1225 a6_1217 "010"
alignment_part a6_1226 a6_1225 "000"
alignment_part a6_1227 a6_1226 "00"
alignment_part a6_1228 a6_1227 "000"
alignment_part a6_1229 a6_1228 "00"
alignment_part a6_1230 a6_1229 "000"
alignment_part a6_1231 a6_1230 "00"
alignment_part a6_1232 a6_1231 "000"
alignment_part a6_1233 a6_1232 "00"
alignment_part a6_1234 a6_1233 "000"
alignment_part a6_1235 a6_1232 "010"
alignment_part a6_1236 a6_1230 "010"
alignment_part a6_1237 a6_1228 "010"
alignment_part a6_1238 a6_1226 "010"
alignment_part a6_1239 a6_1238 "000"
alignment_part a6_1240 a6_1239 "000"
alignment_part a6_1241 a6_1240 "00"
alignment_part a6_1242 a6_1240 "010"
alignment_part a6_1243 a6_1242 "00"
alignment_part a6_1244 a6_1242 "010"
alignment_part a6_1245 a6_1211 "01"
alignment_part a6_1246 a6_1245 "000"
alignment_part a6_1247 a6_1246 "000"
alignment_part a6_1248 a6_1247 "00"
alignment_part a6_1249 a6_1247 "010"
alignment_part a6_1250 a6_1249 "000"
alignment_part a6_1251 a6_1250 "000"
alignment_part a6_1252 a6_1251 "00"
alignment_part a6_1253 a6_1251 "010"
alignment_part a6_1254 a6_1253 "00"
alignment_part a6_1255 a6_1253 "010"
alignment_part a6_1256 a6_1245 "001"
alignment_part a6_1257 a6_1256 "00"
alignment_part a6_1258 a6_1257 "00"
alignment_part a6_1259 a6_1258 "00"
alignment_part a6_1260 a6_1259 "00"
alignment_part a6_1261 a6_1260 "00"
alignment_part a6_1262 a6_1260 "01"
alignment_part a6_1263 a6_1262 "000"
alignment_part a6_1264 a6_1263 "00"
alignment_part a6_1265 a6_1263 "010"
alignment_part a6_1266 a6_1265 "000"
alignment_part a6_1267 a6_1266 "000"
alignment_part a6_1268 a6_1267 "000"
alignment_part a6_1269 a6_1268 "00"
alignment_part a6_1270 a6_1268 "010"
alignment_part a6_1271 a6_1270 "00"
alignment_part a6_1272 a6_1270 "010"
alignment_part a6_1273 a6_1259 "010"
alignment_part a6_1274 a6_1273 "00"
alignment_part a6_1275 a6_1273 "01"
alignment_part a6_1276 a6_1275 "000"
alignment_part a6_1277 a6_1276 "00"
alignment_part a6_1278 a6_1277 "000"
alignment_part a6_1279 a6_1278 "00"
alignment_part a6_1280 a6_1278 "010"
alignment_part a6_1281 a6_1280 "000"
alignment_part a6_1282 a6_1281 "000"
alignment_part a6_1283 a6_1282 "00"
alignment_part a6_1284 a6_1282 "010"
alignment_part a6_1285 a6_1284 "00"
alignment_part a6_1286 a6_1284 "010"
alignment_part a6_1287 a6_1276 "010"
alignment_part a6_1288 a6_1287 "00"
alignment_part a6_1289 a6_1288 "000"
alignment_part a6_1290 a6_1289 "00"
alignment_part a6_1291 a6_1289 "010"
alignment_part a6_1292 a6_1291 "000"
alignment_part a6_1293 a6_1292 "000"
alignment_part a6_1294 a6_1293 "00"
alignment_part a6_1295 a6_1293 "010"
alignment_part a6_1296 a6_1295 "00"
alignment_part a6_1297 a6_1295 "010"
alignment_part a6_1298 a6_1287 "01"
alignment_part a6_1299 a6_1258 "010"
alignment_part a6_1300 a6_1299 "0"
alignment_part a6_1301 a6_1300 "00"
alignment_part a6_1302 a6_1301 "000"
alignment_part a6_1303 a6_1302 "00"
alignment_part a6_1304 a6_1302 "010"
alignment_part a6_1305 a6_1304 "000"
alignment_part a6_1306 a6_1305 "000"
alignment_part a6_1307 a6_1306 "00"
alignment_part a6_1308 a6_1306 "010"
alignment_part a6_1309 a6_1308 "00"
alignment_part a6_1310 a6_1308 "010"
alignment_part a6_1311 a6_1300 "01"
alignment_part a6_1312 a6_1257 "010"
alignment_part a6_1313 a6_1312 "0"
alignment_part a6_1314 a6_1313 "00"
alignment_part a6_1315 a6_1314 "00"
alignment_part a6_1316 a6_1314 "010"
alignment_part a6_1317 a6_1316 "000"
alignment_part a6_1318 a6_1317 "00"
alignment_part a6_1319 a6_1317 "010"
alignment_part a6_1320 a6_1319 "000"
alignment_part a6_1321 a6_1320 "000"
alignment_part a6_1322 a6_1321 "00"
alignment_part a6_1323 a6_1321 "010"
alignment_part a6_1324 a6_1323 "00"
alignment_part a6_1325 a6_1323 "010"
alignment_part a6_1326 a6_1313 "01"
alignment_part a6_1327 a6_1326 "000"
alignment_part a6_1328 a6_1327 "00"
alignment_part a6_1329 a6_1327 "010"
alignment_part a6_1330 a6_1329 "000"
alignment_part a6_1331 a6_1330 "000"
alignment_part a6_1332 a6_1331 "00"
alignment_part a6_1333 a6_1331 "010"
alignment_part a6_1334 a6_1333 "00"
alignment_part a6_1335 a6_1333 "010"
alignment_part a6_1336 a6_1256 "01"
alignment_part a6_1337 a6_1336 "000"
alignment_part a6_1338 a6_1337 "00"
alignment_part a6_1339 a6_1337 "010"
alignment_part a6_1340 a6_1339 "000"
alignment_part a6_1341 a6_1340 "000"
alignment_part a6_1342 a6_1341 "00"
alignment_part a6_1343 a6_1341 "010"
alignment_part a6_1344 a6_1343 "00"
alignment_part a6_1345 a6_1343 "010"
alignment_part a6_1346 a6_850 "010"
alignment_part a6_1347 a6_1346 "00"
alignment_part a6_1348 a6_1347 "00"
alignment_part a6_1349 a6_1348 "00"
alignment_part a6_1350 a6_1349 "00"
alignment_part a6_1351 a6_1349 "01"
alignment_part a6_1352 a6_1351 "000"
alignment_part a6_1353 a6_1352 "00"
alignment_part a6_1354 a6_1352 "010"
alignment_part a6_1355 a6_1354 "000"
alignment_part a6_1356 a6_1355 "000"
alignment_part a6_1357 a6_1356 "000"
alignment_part a6_1358 a6_1357 "00"
alignment_part a6_1359 a6_1357 "010"
alignment_part a6_1360 a6_1359 "00"
alignment_part a6_1361 a6_1359 "010"
alignment_part a6_1362 a6_1348 "010"
alignment_part a6_1363 a6_1362 "00"
alignment_part a6_1364 a6_1362 "01"
alignment_part a6_1365 a6_1364 "000"
alignment_part a6_1366 a6_1365 "00"
alignment_part a6_1367 a6_1366 "000"
alignment_part a6_1368 a6_1367 "00"
alignment_part a6_1369 a6_1367 "010"
alignment_part a6_1370 a6_1369 "000"
alignment_part a6_1371 a6_1370 "000"
alignment_part a6_1372 a6_1371 "00"
alignment_part a6_1373 a6_1371 "010"
alignment_part a6_1374 a6_1373 "00"
alignment_part a6_1375 a6_1373 "010"
alignment_part a6_1376 a6_1365 "010"
alignment_part a6_1377 a6_1376 "00"
alignment_part a6_1378 a6_1377 "000"
alignment_part a6_1379 a6_1378 "00"
alignment_part a6_1380 a6_1378 "010"
alignment_part a6_1381 a6_1380 "000"
alignment_part a6_1382 a6_1381 "000"
alignment_part a6_1383 a6_1382 "00"
alignment_part a6_1384 a6_1382 "010"
alignment_part a6_1385 a6_1384 "00"
alignment_part a6_1386 a6_1384 "010"
alignment_part a6_1387 a6_1376 "01"
alignment_part a6_1388 a6_1347 "010"
alignment_part a6_1389 a6_1388 "0"
alignment_part a6_1390 a6_1389 "00"
alignment_part a6_1391 a6_1390 "000"
alignment_part a6_1392 a6_1391 "00"
alignment_part a6_1393 a6_1391 "010"
alignment_part a6_1394 a6_1393 "000"
alignment_part a6_1395 a6_1394 "000"
alignment_part a6_1396 a6_1395 "00"
alignment_part a6_1397 a6_1395 "010"
alignment_part a6_1398 a6_1397 "00"
alignment_part a6_1399 a6_1397 "010"
alignment_part a6_1400 a6_1389 "01"
alignment_part a6_1401 a6_1346 "01"
alignment_part a6_1402 a6_1401 "000"
alignment_part a6_1403 a6_1402 "00"
alignment_part a6_1404 a6_1403 "00"
alignment_part a6_1405 a6_1404 "00"
alignment_part a6_1406 a6_1405 "00"
alignment_part a6_1407 a6_1405 "01"
alignment_part a6_1408 a6_1407 "000"
alignment_part a6_1409 a6_1408 "00"
alignment_part a6_1410 a6_1408 "010"
alignment_part a6_1411 a6_1410 "000"
alignment_part a6_1412 a6_1411 "000"
alignment_part a6_1413 a6_1412 "000"
alignment_part a6_1414 a6_1413 "00"
alignment_part a6_1415 a6_1413 "010"
alignment_part a6_1416 a6_1415 "00"
alignment_part a6_1417 a6_1415 "010"
alignment_part a6_1418 a6_1404 "010"
alignment_part a6_1419 a6_1418 "00"
alignment_part a6_1420 a6_1418 "01"
alignment_part a6_1421 a6_1420 "000"
alignment_part a6_1422 a6_1421 "00"
alignment_part a6_1423 a6_1422 "000"
alignment_part a6_1424 a6_1423 "00"
alignment_part a6_1425 a6_1423 "010"
alignment_part a6_1426 a6_1425 "000"
alignment_part a6_1427 a6_1426 "000"
alignment_part a6_1428 a6_1427 "00"
alignment_part a6_1429 a6_1427 "010"
alignment_part a6_1430 a6_1429 "00"
alignment_part a6_1431 a6_1429 "010"
alignment_part a6_1432 a6_1421 "010"
alignment_part a6_1433 a6_1432 "00"
alignment_part a6_1434 a6_1433 "000"
alignment_part a6_1435 a6_1434 "00"
alignment_part a6_1436 a6_1434 "010"
alignment_part a6_1437 a6_1436 "000"
alignment_part a6_1438 a6_1437 "000"
alignment_part a6_1439 a6_1438 "00"
alignment_part a6_1440 a6_1438 "010"
alignment_part a6_1441 a6_1440 "00"
alignment_part a6_1442 a6_1440 "010"
alignment_part a6_1443 a6_1432 "01"
alignment_part a6_1444 a6_1403 "010"
alignment_part a6_1445 a6_1444 "0"
alignment_part a6_1446 a6_1445 "00"
alignment_part a6_1447 a6_1446 "000"
alignment_part a6_1448 a6_1447 "00"
alignment_part a6_1449 a6_1447 "010"
alignment_part a6_1450 a6_1449 "000"
alignment_part a6_1451 a6_1450 "000"
alignment_part a6_1452 a6_1451 "00"
alignment_part a6_1453 a6_1451 "010"
alignment_part a6_1454 a6_1453 "00"
alignment_part a6_1455 a6_1453 "010"
alignment_part a6_1456 a6_1445 "01"
alignment_part a6_1457 a6_1402 "010"
alignment_part a6_1458 a6_1457 "00"
alignment_part a6_1459 a6_1458 "00"
alignment_part a6_1460 a6_1458 "01"
alignment_part a6_1461 a6_1460 "000"
alignment_part a6_1462 a6_1461 "000"
alignment_part a6_1463 a6_1462 "00"
alignment_part a6_1464 a6_1463 "000"
alignment_part a6_1465 a6_1464 "00"
alignment_part a6_1466 a6_1464 "010"
alignment_part a6_1467 a6_1466 "000"
alignment_part a6_1468 a6_1467 "000"
alignment_part a6_1469 a6_1468 "00"
alignment_part a6_1470 a6_1468 "010"
alignment_part a6_1471 a6_1470 "00"
alignment_part a6_1472 a6_1470 "010"
alignment_part a6_1473 a6_1462 "010"
alignment_part a6_1474 a6_1473 "00"
alignment_part a6_1475 a6_1474 "000"
alignment_part a6_1476 a6_1475 "00"
alignment_part a6_1477 a6_1475 "010"
alignment_part a6_1478 a6_1477 "000"
alignment_part a6_1479 a6_1478 "000"
alignment_part a6_1480 a6_1479 "00"
alignment_part a6_1481 a6_1479 "010"
alignment_part a6_1482 a6_1481 "00"
alignment_part a6_1483 a6_1481 "010"
alignment_part a6_1484 a6_1473 "010"
alignment_part a6_1485 a6_1484 "000"
alignment_part a6_1486 a6_1485 "00"
alignment_part a6_1487 a6_1485 "010"
alignment_part a6_1488 a6_1487 "000"
alignment_part a6_1489 a6_1488 "000"
alignment_part a6_1490 a6_1489 "00"
alignment_part a6_1491 a6_1489 "010"
alignment_part a6_1492 a6_1491 "00"
alignment_part a6_1493 a6_1491 "010"
alignment_part a6_1494 a6_1457 "010"
alignment_part a6_1495 a6_1494 "00"
alignment_part a6_1496 a6_1494 "01"
alignment_part a6_1497 a6_1496 "000"
alignment_part a6_1498 a6_1497 "000"
alignment_part a6_1499 a6_1498 "00"
alignment_part a6_1500 a6_1498 "010"
alignment_part a6_1501 a6_1500 "000"
alignment_part a6_1502 a6_1501 "000"
alignment_part a6_1503 a6_1502 "00"
alignment_part a6_1504 a6_1502 "010"
alignment_part a6_1505 a6_1504 "00"
alignment_part a6_1506 a6_1504 "010"
alignment_part a6_1507 a6_1496 "001"
alignment_part a6_1508 a6_1507 "000"
alignment_part a6_1509 a6_1508 "00"
alignment_part a6_1510 a6_1508 "010"
alignment_part a6_1511 a6_1510 "000"
alignment_part a6_1512 a6_1511 "000"
alignment_part a6_1513 a6_1512 "00"
alignment_part a6_1514 a6_1512 "010"
alignment_part a6_1515 a6_1514 "00"
alignment_part a6_1516 a6_1514 "010"
alignment_leaf a6_1516
alignment_leaf a6_1515
alignment_join a6_1514 "conj" a6_1515 a6_1516
alignment_leaf a6_1513
alignment_join a6_1512 "conj" a6_1513 a6_1514
alignment_lift a6_1511 "ex" a6_1512
alignment_lift a6_1510 "ex" a6_1511
alignment_leaf a6_1509
alignment_join a6_1508 "conj" a6_1509 a6_1510
alignment_lift a6_1507 "ex" a6_1508
alignment_leaf a6_1506
alignment_leaf a6_1505
alignment_join a6_1504 "conj" a6_1505 a6_1506
alignment_leaf a6_1503
alignment_join a6_1502 "conj" a6_1503 a6_1504
alignment_lift a6_1501 "ex" a6_1502
alignment_lift a6_1500 "ex" a6_1501
alignment_leaf a6_1499
alignment_join a6_1498 "conj" a6_1499 a6_1500
alignment_lift a6_1497 "ex" a6_1498
alignment_join a6_1496 "iff" a6_1497 a6_1507
alignment_leaf a6_1495
alignment_join a6_1494 "allImp" a6_1495 a6_1496
alignment_leaf a6_1493
alignment_leaf a6_1492
alignment_join a6_1491 "conj" a6_1492 a6_1493
alignment_leaf a6_1490
alignment_join a6_1489 "conj" a6_1490 a6_1491
alignment_lift a6_1488 "ex" a6_1489
alignment_lift a6_1487 "ex" a6_1488
alignment_leaf a6_1486
alignment_join a6_1485 "conj" a6_1486 a6_1487
alignment_lift a6_1484 "ex" a6_1485
alignment_leaf a6_1483
alignment_leaf a6_1482
alignment_join a6_1481 "conj" a6_1482 a6_1483
alignment_leaf a6_1480
alignment_join a6_1479 "conj" a6_1480 a6_1481
alignment_lift a6_1478 "ex" a6_1479
alignment_lift a6_1477 "ex" a6_1478
alignment_leaf a6_1476
alignment_join a6_1475 "conj" a6_1476 a6_1477
alignment_lift a6_1474 "ex" a6_1475
alignment_join a6_1473 "conj" a6_1474 a6_1484
alignment_leaf a6_1472
alignment_leaf a6_1471
alignment_join a6_1470 "conj" a6_1471 a6_1472
alignment_leaf a6_1469
alignment_join a6_1468 "conj" a6_1469 a6_1470
alignment_lift a6_1467 "ex" a6_1468
alignment_lift a6_1466 "ex" a6_1467
alignment_leaf a6_1465
alignment_join a6_1464 "conj" a6_1465 a6_1466
alignment_lift a6_1463 "ex" a6_1464
alignment_join a6_1462 "conj" a6_1463 a6_1473
alignment_lift a6_1461 "ex" a6_1462
alignment_lift a6_1460 "ex" a6_1461
alignment_leaf a6_1459
alignment_join a6_1458 "allImp" a6_1459 a6_1460
alignment_join a6_1457 "conj" a6_1458 a6_1494
alignment_leaf a6_1456
alignment_leaf a6_1455
alignment_leaf a6_1454
alignment_join a6_1453 "conj" a6_1454 a6_1455
alignment_leaf a6_1452
alignment_join a6_1451 "conj" a6_1452 a6_1453
alignment_lift a6_1450 "ex" a6_1451
alignment_lift a6_1449 "ex" a6_1450
alignment_leaf a6_1448
alignment_join a6_1447 "conj" a6_1448 a6_1449
alignment_lift a6_1446 "ex" a6_1447
alignment_join a6_1445 "allImp" a6_1446 a6_1456
alignment_lift a6_1444 "all" a6_1445
alignment_leaf a6_1443
alignment_leaf a6_1442
alignment_leaf a6_1441
alignment_join a6_1440 "conj" a6_1441 a6_1442
alignment_leaf a6_1439
alignment_join a6_1438 "conj" a6_1439 a6_1440
alignment_lift a6_1437 "ex" a6_1438
alignment_lift a6_1436 "ex" a6_1437
alignment_leaf a6_1435
alignment_join a6_1434 "conj" a6_1435 a6_1436
alignment_lift a6_1433 "ex" a6_1434
alignment_join a6_1432 "allImp" a6_1433 a6_1443
alignment_leaf a6_1431
alignment_leaf a6_1430
alignment_join a6_1429 "conj" a6_1430 a6_1431
alignment_leaf a6_1428
alignment_join a6_1427 "conj" a6_1428 a6_1429
alignment_lift a6_1426 "ex" a6_1427
alignment_lift a6_1425 "ex" a6_1426
alignment_leaf a6_1424
alignment_join a6_1423 "conj" a6_1424 a6_1425
alignment_lift a6_1422 "ex" a6_1423
alignment_join a6_1421 "conj" a6_1422 a6_1432
alignment_lift a6_1420 "ex" a6_1421
alignment_leaf a6_1419
alignment_join a6_1418 "allImp" a6_1419 a6_1420
alignment_leaf a6_1417
alignment_leaf a6_1416
alignment_join a6_1415 "conj" a6_1416 a6_1417
alignment_leaf a6_1414
alignment_join a6_1413 "conj" a6_1414 a6_1415
alignment_lift a6_1412 "ex" a6_1413
alignment_lift a6_1411 "ex" a6_1412
alignment_lift a6_1410 "ex" a6_1411
alignment_leaf a6_1409
alignment_join a6_1408 "conj" a6_1409 a6_1410
alignment_lift a6_1407 "ex" a6_1408
alignment_leaf a6_1406
alignment_join a6_1405 "allImp" a6_1406 a6_1407
alignment_join a6_1404 "conj" a6_1405 a6_1418
alignment_join a6_1403 "conj" a6_1404 a6_1444
alignment_join a6_1402 "conj" a6_1403 a6_1457
alignment_lift a6_1401 "ex" a6_1402
alignment_leaf a6_1400
alignment_leaf a6_1399
alignment_leaf a6_1398
alignment_join a6_1397 "conj" a6_1398 a6_1399
alignment_leaf a6_1396
alignment_join a6_1395 "conj" a6_1396 a6_1397
alignment_lift a6_1394 "ex" a6_1395
alignment_lift a6_1393 "ex" a6_1394
alignment_leaf a6_1392
alignment_join a6_1391 "conj" a6_1392 a6_1393
alignment_lift a6_1390 "ex" a6_1391
alignment_join a6_1389 "allImp" a6_1390 a6_1400
alignment_lift a6_1388 "all" a6_1389
alignment_leaf a6_1387
alignment_leaf a6_1386
alignment_leaf a6_1385
alignment_join a6_1384 "conj" a6_1385 a6_1386
alignment_leaf a6_1383
alignment_join a6_1382 "conj" a6_1383 a6_1384
alignment_lift a6_1381 "ex" a6_1382
alignment_lift a6_1380 "ex" a6_1381
alignment_leaf a6_1379
alignment_join a6_1378 "conj" a6_1379 a6_1380
alignment_lift a6_1377 "ex" a6_1378
alignment_join a6_1376 "allImp" a6_1377 a6_1387
alignment_leaf a6_1375
alignment_leaf a6_1374
alignment_join a6_1373 "conj" a6_1374 a6_1375
alignment_leaf a6_1372
alignment_join a6_1371 "conj" a6_1372 a6_1373
alignment_lift a6_1370 "ex" a6_1371
alignment_lift a6_1369 "ex" a6_1370
alignment_leaf a6_1368
alignment_join a6_1367 "conj" a6_1368 a6_1369
alignment_lift a6_1366 "ex" a6_1367
alignment_join a6_1365 "conj" a6_1366 a6_1376
alignment_lift a6_1364 "ex" a6_1365
alignment_leaf a6_1363
alignment_join a6_1362 "allImp" a6_1363 a6_1364
alignment_leaf a6_1361
alignment_leaf a6_1360
alignment_join a6_1359 "conj" a6_1360 a6_1361
alignment_leaf a6_1358
alignment_join a6_1357 "conj" a6_1358 a6_1359
alignment_lift a6_1356 "ex" a6_1357
alignment_lift a6_1355 "ex" a6_1356
alignment_lift a6_1354 "ex" a6_1355
alignment_leaf a6_1353
alignment_join a6_1352 "conj" a6_1353 a6_1354
alignment_lift a6_1351 "ex" a6_1352
alignment_leaf a6_1350
alignment_join a6_1349 "allImp" a6_1350 a6_1351
alignment_join a6_1348 "conj" a6_1349 a6_1362
alignment_join a6_1347 "conj" a6_1348 a6_1388
alignment_join a6_1346 "allImp" a6_1347 a6_1401
alignment_leaf a6_1345
alignment_leaf a6_1344
alignment_join a6_1343 "conj" a6_1344 a6_1345
alignment_leaf a6_1342
alignment_join a6_1341 "conj" a6_1342 a6_1343
alignment_lift a6_1340 "ex" a6_1341
alignment_lift a6_1339 "ex" a6_1340
alignment_leaf a6_1338
alignment_join a6_1337 "conj" a6_1338 a6_1339
alignment_lift a6_1336 "ex" a6_1337
alignment_leaf a6_1335
alignment_leaf a6_1334
alignment_join a6_1333 "conj" a6_1334 a6_1335
alignment_leaf a6_1332
alignment_join a6_1331 "conj" a6_1332 a6_1333
alignment_lift a6_1330 "ex" a6_1331
alignment_lift a6_1329 "ex" a6_1330
alignment_leaf a6_1328
alignment_join a6_1327 "conj" a6_1328 a6_1329
alignment_lift a6_1326 "ex" a6_1327
alignment_leaf a6_1325
alignment_leaf a6_1324
alignment_join a6_1323 "conj" a6_1324 a6_1325
alignment_leaf a6_1322
alignment_join a6_1321 "conj" a6_1322 a6_1323
alignment_lift a6_1320 "ex" a6_1321
alignment_lift a6_1319 "ex" a6_1320
alignment_leaf a6_1318
alignment_join a6_1317 "conj" a6_1318 a6_1319
alignment_lift a6_1316 "ex" a6_1317
alignment_leaf a6_1315
alignment_join a6_1314 "conj" a6_1315 a6_1316
alignment_join a6_1313 "allImp" a6_1314 a6_1326
alignment_lift a6_1312 "all" a6_1313
alignment_leaf a6_1311
alignment_leaf a6_1310
alignment_leaf a6_1309
alignment_join a6_1308 "conj" a6_1309 a6_1310
alignment_leaf a6_1307
alignment_join a6_1306 "conj" a6_1307 a6_1308
alignment_lift a6_1305 "ex" a6_1306
alignment_lift a6_1304 "ex" a6_1305
alignment_leaf a6_1303
alignment_join a6_1302 "conj" a6_1303 a6_1304
alignment_lift a6_1301 "ex" a6_1302
alignment_join a6_1300 "allImp" a6_1301 a6_1311
alignment_lift a6_1299 "all" a6_1300
alignment_leaf a6_1298
alignment_leaf a6_1297
alignment_leaf a6_1296
alignment_join a6_1295 "conj" a6_1296 a6_1297
alignment_leaf a6_1294
alignment_join a6_1293 "conj" a6_1294 a6_1295
alignment_lift a6_1292 "ex" a6_1293
alignment_lift a6_1291 "ex" a6_1292
alignment_leaf a6_1290
alignment_join a6_1289 "conj" a6_1290 a6_1291
alignment_lift a6_1288 "ex" a6_1289
alignment_join a6_1287 "allImp" a6_1288 a6_1298
alignment_leaf a6_1286
alignment_leaf a6_1285
alignment_join a6_1284 "conj" a6_1285 a6_1286
alignment_leaf a6_1283
alignment_join a6_1282 "conj" a6_1283 a6_1284
alignment_lift a6_1281 "ex" a6_1282
alignment_lift a6_1280 "ex" a6_1281
alignment_leaf a6_1279
alignment_join a6_1278 "conj" a6_1279 a6_1280
alignment_lift a6_1277 "ex" a6_1278
alignment_join a6_1276 "conj" a6_1277 a6_1287
alignment_lift a6_1275 "ex" a6_1276
alignment_leaf a6_1274
alignment_join a6_1273 "allImp" a6_1274 a6_1275
alignment_leaf a6_1272
alignment_leaf a6_1271
alignment_join a6_1270 "conj" a6_1271 a6_1272
alignment_leaf a6_1269
alignment_join a6_1268 "conj" a6_1269 a6_1270
alignment_lift a6_1267 "ex" a6_1268
alignment_lift a6_1266 "ex" a6_1267
alignment_lift a6_1265 "ex" a6_1266
alignment_leaf a6_1264
alignment_join a6_1263 "conj" a6_1264 a6_1265
alignment_lift a6_1262 "ex" a6_1263
alignment_leaf a6_1261
alignment_join a6_1260 "allImp" a6_1261 a6_1262
alignment_join a6_1259 "conj" a6_1260 a6_1273
alignment_join a6_1258 "conj" a6_1259 a6_1299
alignment_join a6_1257 "conj" a6_1258 a6_1312
alignment_join a6_1256 "allImp" a6_1257 a6_1336
alignment_leaf a6_1255
alignment_leaf a6_1254
alignment_join a6_1253 "conj" a6_1254 a6_1255
alignment_leaf a6_1252
alignment_join a6_1251 "conj" a6_1252 a6_1253
alignment_lift a6_1250 "ex" a6_1251
alignment_lift a6_1249 "ex" a6_1250
alignment_leaf a6_1248
alignment_join a6_1247 "conj" a6_1248 a6_1249
alignment_lift a6_1246 "ex" a6_1247
alignment_join a6_1245 "iff" a6_1246 a6_1256
alignment_leaf a6_1244
alignment_leaf a6_1243
alignment_join a6_1242 "conj" a6_1243 a6_1244
alignment_leaf a6_1241
alignment_join a6_1240 "conj" a6_1241 a6_1242
alignment_lift a6_1239 "ex" a6_1240
alignment_lift a6_1238 "ex" a6_1239
alignment_leaf a6_1237
alignment_leaf a6_1236
alignment_leaf a6_1235
alignment_leaf a6_1234
alignment_lift a6_1233 "ex" a6_1234
alignment_join a6_1232 "conj" a6_1233 a6_1235
alignment_lift a6_1231 "ex" a6_1232
alignment_join a6_1230 "conj" a6_1231 a6_1236
alignment_lift a6_1229 "ex" a6_1230
alignment_join a6_1228 "conj" a6_1229 a6_1237
alignment_lift a6_1227 "ex" a6_1228
alignment_join a6_1226 "conj" a6_1227 a6_1238
alignment_lift a6_1225 "ex" a6_1226
alignment_leaf a6_1224
alignment_leaf a6_1223
alignment_join a6_1222 "conj" a6_1223 a6_1224
alignment_leaf a6_1221
alignment_join a6_1220 "conj" a6_1221 a6_1222
alignment_lift a6_1219 "ex" a6_1220
alignment_lift a6_1218 "ex" a6_1219
alignment_join a6_1217 "conj" a6_1218 a6_1225
alignment_lift a6_1216 "ex" a6_1217
alignment_leaf a6_1215
alignment_join a6_1214 "conj" a6_1215 a6_1216
alignment_leaf a6_1213
alignment_join a6_1212 "conj" a6_1213 a6_1214
alignment_join a6_1211 "allImp" a6_1212 a6_1245
alignment_lift a6_1210 "all" a6_1211
alignment_lift a6_1209 "all" a6_1210
alignment_leaf a6_1208
alignment_leaf a6_1207
alignment_join a6_1206 "conj" a6_1207 a6_1208
alignment_leaf a6_1205
alignment_join a6_1204 "conj" a6_1205 a6_1206
alignment_lift a6_1203 "ex" a6_1204
alignment_lift a6_1202 "ex" a6_1203
alignment_leaf a6_1201
alignment_join a6_1200 "conj" a6_1201 a6_1202
alignment_lift a6_1199 "ex" a6_1200
alignment_leaf a6_1198
alignment_leaf a6_1197
alignment_join a6_1196 "conj" a6_1197 a6_1198
alignment_leaf a6_1195
alignment_join a6_1194 "conj" a6_1195 a6_1196
alignment_lift a6_1193 "ex" a6_1194
alignment_lift a6_1192 "ex" a6_1193
alignment_leaf a6_1191
alignment_join a6_1190 "conj" a6_1191 a6_1192
alignment_lift a6_1189 "ex" a6_1190
alignment_join a6_1188 "imp" a6_1189 a6_1199
alignment_leaf a6_1187
alignment_leaf a6_1186
alignment_join a6_1185 "conj" a6_1186 a6_1187
alignment_leaf a6_1184
alignment_join a6_1183 "conj" a6_1184 a6_1185
alignment_lift a6_1182 "ex" a6_1183
alignment_lift a6_1181 "ex" a6_1182
alignment_leaf a6_1180
alignment_join a6_1179 "conj" a6_1180 a6_1181
alignment_lift a6_1178 "ex" a6_1179
alignment_join a6_1177 "iff" a6_1178 a6_1188
alignment_leaf a6_1176
alignment_leaf a6_1175
alignment_join a6_1174 "conj" a6_1175 a6_1176
alignment_leaf a6_1173
alignment_join a6_1172 "conj" a6_1173 a6_1174
alignment_lift a6_1171 "ex" a6_1172
alignment_lift a6_1170 "ex" a6_1171
alignment_leaf a6_1169
alignment_leaf a6_1168
alignment_leaf a6_1167
alignment_lift a6_1166 "ex" a6_1167
alignment_join a6_1165 "conj" a6_1166 a6_1168
alignment_lift a6_1164 "ex" a6_1165
alignment_join a6_1163 "conj" a6_1164 a6_1169
alignment_lift a6_1162 "ex" a6_1163
alignment_join a6_1161 "conj" a6_1162 a6_1170
alignment_lift a6_1160 "ex" a6_1161
alignment_leaf a6_1159
alignment_leaf a6_1158
alignment_join a6_1157 "conj" a6_1158 a6_1159
alignment_leaf a6_1156
alignment_join a6_1155 "conj" a6_1156 a6_1157
alignment_lift a6_1154 "ex" a6_1155
alignment_lift a6_1153 "ex" a6_1154
alignment_join a6_1152 "conj" a6_1153 a6_1160
alignment_lift a6_1151 "ex" a6_1152
alignment_leaf a6_1150
alignment_join a6_1149 "conj" a6_1150 a6_1151
alignment_leaf a6_1148
alignment_join a6_1147 "conj" a6_1148 a6_1149
alignment_join a6_1146 "allImp" a6_1147 a6_1177
alignment_lift a6_1145 "all" a6_1146
alignment_lift a6_1144 "all" a6_1145
alignment_join a6_1143 "conj" a6_1144 a6_1209
alignment_leaf a6_1142
alignment_leaf a6_1141
alignment_join a6_1140 "conj" a6_1141 a6_1142
alignment_leaf a6_1139
alignment_join a6_1138 "conj" a6_1139 a6_1140
alignment_lift a6_1137 "ex" a6_1138
alignment_lift a6_1136 "ex" a6_1137
alignment_leaf a6_1135
alignment_join a6_1134 "conj" a6_1135 a6_1136
alignment_lift a6_1133 "ex" a6_1134
alignment_lift a6_1132 "neg" a6_1133
alignment_leaf a6_1131
alignment_leaf a6_1130
alignment_join a6_1129 "conj" a6_1130 a6_1131
alignment_leaf a6_1128
alignment_join a6_1127 "conj" a6_1128 a6_1129
alignment_lift a6_1126 "ex" a6_1127
alignment_lift a6_1125 "ex" a6_1126
alignment_leaf a6_1124
alignment_join a6_1123 "conj" a6_1124 a6_1125
alignment_lift a6_1122 "ex" a6_1123
alignment_join a6_1121 "iff" a6_1122 a6_1132
alignment_leaf a6_1120
alignment_leaf a6_1119
alignment_join a6_1118 "conj" a6_1119 a6_1120
alignment_leaf a6_1117
alignment_join a6_1116 "conj" a6_1117 a6_1118
alignment_lift a6_1115 "ex" a6_1116
alignment_lift a6_1114 "ex" a6_1115
alignment_leaf a6_1113
alignment_leaf a6_1112
alignment_lift a6_1111 "ex" a6_1112
alignment_join a6_1110 "conj" a6_1111 a6_1113
alignment_lift a6_1109 "ex" a6_1110
alignment_join a6_1108 "conj" a6_1109 a6_1114
alignment_lift a6_1107 "ex" a6_1108
alignment_leaf a6_1106
alignment_join a6_1105 "conj" a6_1106 a6_1107
alignment_join a6_1104 "allImp" a6_1105 a6_1121
alignment_lift a6_1103 "all" a6_1104
alignment_join a6_1102 "conj" a6_1103 a6_1143
alignment_leaf a6_1101
alignment_leaf a6_1100
alignment_leaf a6_1099
alignment_join a6_1098 "conj" a6_1099 a6_1100
alignment_leaf a6_1097
alignment_join a6_1096 "conj" a6_1097 a6_1098
alignment_lift a6_1095 "ex" a6_1096
alignment_lift a6_1094 "ex" a6_1095
alignment_leaf a6_1093
alignment_join a6_1092 "conj" a6_1093 a6_1094
alignment_lift a6_1091 "ex" a6_1092
alignment_join a6_1090 "conj" a6_1091 a6_1101
alignment_leaf a6_1089
alignment_leaf a6_1088
alignment_join a6_1087 "conj" a6_1088 a6_1089
alignment_leaf a6_1086
alignment_join a6_1085 "conj" a6_1086 a6_1087
alignment_lift a6_1084 "ex" a6_1085
alignment_lift a6_1083 "ex" a6_1084
alignment_leaf a6_1082
alignment_join a6_1081 "conj" a6_1082 a6_1083
alignment_lift a6_1080 "ex" a6_1081
alignment_join a6_1079 "conj" a6_1080 a6_1090
alignment_lift a6_1078 "ex" a6_1079
alignment_lift a6_1077 "ex" a6_1078
alignment_leaf a6_1076
alignment_leaf a6_1075
alignment_join a6_1074 "conj" a6_1075 a6_1076
alignment_leaf a6_1073
alignment_join a6_1072 "conj" a6_1073 a6_1074
alignment_lift a6_1071 "ex" a6_1072
alignment_lift a6_1070 "ex" a6_1071
alignment_leaf a6_1069
alignment_join a6_1068 "conj" a6_1069 a6_1070
alignment_lift a6_1067 "ex" a6_1068
alignment_join a6_1066 "iff" a6_1067 a6_1077
alignment_leaf a6_1065
alignment_leaf a6_1064
alignment_join a6_1063 "conj" a6_1064 a6_1065
alignment_leaf a6_1062
alignment_join a6_1061 "conj" a6_1062 a6_1063
alignment_lift a6_1060 "ex" a6_1061
alignment_lift a6_1059 "ex" a6_1060
alignment_leaf a6_1058
alignment_lift a6_1057 "ex" a6_1058
alignment_join a6_1056 "conj" a6_1057 a6_1059
alignment_lift a6_1055 "ex" a6_1056
alignment_leaf a6_1054
alignment_leaf a6_1053
alignment_join a6_1052 "conj" a6_1053 a6_1054
alignment_leaf a6_1051
alignment_join a6_1050 "conj" a6_1051 a6_1052
alignment_lift a6_1049 "ex" a6_1050
alignment_lift a6_1048 "ex" a6_1049
alignment_join a6_1047 "conj" a6_1048 a6_1055
alignment_lift a6_1046 "ex" a6_1047
alignment_leaf a6_1045
alignment_join a6_1044 "conj" a6_1045 a6_1046
alignment_leaf a6_1043
alignment_join a6_1042 "conj" a6_1043 a6_1044
alignment_join a6_1041 "allImp" a6_1042 a6_1066
alignment_lift a6_1040 "all" a6_1041
alignment_lift a6_1039 "all" a6_1040
alignment_join a6_1038 "conj" a6_1039 a6_1102
alignment_leaf a6_1037
alignment_leaf a6_1036
alignment_leaf a6_1035
alignment_join a6_1034 "conj" a6_1035 a6_1036
alignment_leaf a6_1033
alignment_join a6_1032 "conj" a6_1033 a6_1034
alignment_lift a6_1031 "ex" a6_1032
alignment_lift a6_1030 "ex" a6_1031
alignment_leaf a6_1029
alignment_join a6_1028 "conj" a6_1029 a6_1030
alignment_lift a6_1027 "ex" a6_1028
alignment_join a6_1026 "conj" a6_1027 a6_1037
alignment_leaf a6_1025
alignment_leaf a6_1024
alignment_join a6_1023 "conj" a6_1024 a6_1025
alignment_leaf a6_1022
alignment_join a6_1021 "conj" a6_1022 a6_1023
alignment_lift a6_1020 "ex" a6_1021
alignment_lift a6_1019 "ex" a6_1020
alignment_leaf a6_1018
alignment_join a6_1017 "conj" a6_1018 a6_1019
alignment_lift a6_1016 "ex" a6_1017
alignment_join a6_1015 "conj" a6_1016 a6_1026
alignment_lift a6_1014 "ex" a6_1015
alignment_lift a6_1013 "ex" a6_1014
alignment_leaf a6_1012
alignment_leaf a6_1011
alignment_join a6_1010 "conj" a6_1011 a6_1012
alignment_leaf a6_1009
alignment_join a6_1008 "conj" a6_1009 a6_1010
alignment_lift a6_1007 "ex" a6_1008
alignment_lift a6_1006 "ex" a6_1007
alignment_leaf a6_1005
alignment_join a6_1004 "conj" a6_1005 a6_1006
alignment_lift a6_1003 "ex" a6_1004
alignment_join a6_1002 "iff" a6_1003 a6_1013
alignment_leaf a6_1001
alignment_leaf a6_1000
alignment_join a6_999 "conj" a6_1000 a6_1001
alignment_leaf a6_998
alignment_join a6_997 "conj" a6_998 a6_999
alignment_lift a6_996 "ex" a6_997
alignment_lift a6_995 "ex" a6_996
alignment_leaf a6_994
alignment_join a6_993 "conj" a6_994 a6_995
alignment_lift a6_992 "ex" a6_993
alignment_leaf a6_991
alignment_leaf a6_990
alignment_join a6_989 "conj" a6_990 a6_991
alignment_leaf a6_988
alignment_join a6_987 "conj" a6_988 a6_989
alignment_lift a6_986 "ex" a6_987
alignment_lift a6_985 "ex" a6_986
alignment_join a6_984 "conj" a6_985 a6_992
alignment_lift a6_983 "ex" a6_984
alignment_leaf a6_982
alignment_join a6_981 "conj" a6_982 a6_983
alignment_leaf a6_980
alignment_join a6_979 "conj" a6_980 a6_981
alignment_join a6_978 "allImp" a6_979 a6_1002
alignment_lift a6_977 "all" a6_978
alignment_lift a6_976 "all" a6_977
alignment_join a6_975 "conj" a6_976 a6_1038
alignment_leaf a6_974
alignment_leaf a6_973
alignment_leaf a6_972
alignment_join a6_971 "conj" a6_972 a6_973
alignment_leaf a6_970
alignment_join a6_969 "conj" a6_970 a6_971
alignment_lift a6_968 "ex" a6_969
alignment_lift a6_967 "ex" a6_968
alignment_leaf a6_966
alignment_join a6_965 "conj" a6_966 a6_967
alignment_lift a6_964 "ex" a6_965
alignment_join a6_963 "allImp" a6_964 a6_974
alignment_lift a6_962 "all" a6_963
alignment_leaf a6_961
alignment_leaf a6_960
alignment_leaf a6_959
alignment_join a6_958 "conj" a6_959 a6_960
alignment_leaf a6_957
alignment_join a6_956 "conj" a6_957 a6_958
alignment_lift a6_955 "ex" a6_956
alignment_lift a6_954 "ex" a6_955
alignment_leaf a6_953
alignment_join a6_952 "conj" a6_953 a6_954
alignment_lift a6_951 "ex" a6_952
alignment_join a6_950 "allImp" a6_951 a6_961
alignment_leaf a6_949
alignment_leaf a6_948
alignment_join a6_947 "conj" a6_948 a6_949
alignment_leaf a6_946
alignment_join a6_945 "conj" a6_946 a6_947
alignment_lift a6_944 "ex" a6_945
alignment_lift a6_943 "ex" a6_944
alignment_leaf a6_942
alignment_join a6_941 "conj" a6_942 a6_943
alignment_lift a6_940 "ex" a6_941
alignment_join a6_939 "conj" a6_940 a6_950
alignment_lift a6_938 "ex" a6_939
alignment_leaf a6_937
alignment_join a6_936 "allImp" a6_937 a6_938
alignment_leaf a6_935
alignment_leaf a6_934
alignment_join a6_933 "conj" a6_934 a6_935
alignment_leaf a6_932
alignment_join a6_931 "conj" a6_932 a6_933
alignment_lift a6_930 "ex" a6_931
alignment_lift a6_929 "ex" a6_930
alignment_lift a6_928 "ex" a6_929
alignment_leaf a6_927
alignment_join a6_926 "conj" a6_927 a6_928
alignment_lift a6_925 "ex" a6_926
alignment_leaf a6_924
alignment_join a6_923 "allImp" a6_924 a6_925
alignment_join a6_922 "conj" a6_923 a6_936
alignment_join a6_921 "conj" a6_922 a6_962
alignment_join a6_920 "allImp" a6_921 a6_975
alignment_leaf a6_919
alignment_leaf a6_918
alignment_join a6_917 "conj" a6_918 a6_919
alignment_leaf a6_916
alignment_join a6_915 "conj" a6_916 a6_917
alignment_lift a6_914 "ex" a6_915
alignment_lift a6_913 "ex" a6_914
alignment_leaf a6_912
alignment_leaf a6_911
alignment_leaf a6_910
alignment_join a6_909 "conj" a6_910 a6_911
alignment_leaf a6_908
alignment_join a6_907 "conj" a6_908 a6_909
alignment_lift a6_906 "ex" a6_907
alignment_lift a6_905 "ex" a6_906
alignment_leaf a6_904
alignment_join a6_903 "conj" a6_904 a6_905
alignment_lift a6_902 "ex" a6_903
alignment_join a6_901 "allImp" a6_902 a6_912
alignment_lift a6_900 "all" a6_901
alignment_leaf a6_899
alignment_leaf a6_898
alignment_leaf a6_897
alignment_join a6_896 "conj" a6_897 a6_898
alignment_leaf a6_895
alignment_join a6_894 "conj" a6_895 a6_896
alignment_lift a6_893 "ex" a6_894
alignment_lift a6_892 "ex" a6_893
alignment_leaf a6_891
alignment_join a6_890 "conj" a6_891 a6_892
alignment_lift a6_889 "ex" a6_890
alignment_join a6_888 "allImp" a6_889 a6_899
alignment_leaf a6_887
alignment_leaf a6_886
alignment_join a6_885 "conj" a6_886 a6_887
alignment_leaf a6_884
alignment_join a6_883 "conj" a6_884 a6_885
alignment_lift a6_882 "ex" a6_883
alignment_lift a6_881 "ex" a6_882
alignment_leaf a6_880
alignment_join a6_879 "conj" a6_880 a6_881
alignment_lift a6_878 "ex" a6_879
alignment_join a6_877 "conj" a6_878 a6_888
alignment_lift a6_876 "ex" a6_877
alignment_leaf a6_875
alignment_join a6_874 "allImp" a6_875 a6_876
alignment_leaf a6_873
alignment_leaf a6_872
alignment_join a6_871 "conj" a6_872 a6_873
alignment_leaf a6_870
alignment_join a6_869 "conj" a6_870 a6_871
alignment_lift a6_868 "ex" a6_869
alignment_lift a6_867 "ex" a6_868
alignment_lift a6_866 "ex" a6_867
alignment_leaf a6_865
alignment_join a6_864 "conj" a6_865 a6_866
alignment_lift a6_863 "ex" a6_864
alignment_leaf a6_862
alignment_join a6_861 "allImp" a6_862 a6_863
alignment_join a6_860 "conj" a6_861 a6_874
alignment_join a6_859 "conj" a6_860 a6_900
alignment_join a6_858 "conj" a6_859 a6_913
alignment_lift a6_857 "ex" a6_858
alignment_leaf a6_856
alignment_join a6_855 "conj" a6_856 a6_857
alignment_lift a6_854 "ex" a6_855
alignment_leaf a6_853
alignment_join a6_852 "allImp" a6_853 a6_854
alignment_join a6_851 "conj" a6_852 a6_920
alignment_join a6_850 "conj" a6_851 a6_1346
alignment_leaf a6_849
alignment_leaf a6_848
alignment_join a6_847 "conj" a6_848 a6_849
alignment_leaf a6_846
alignment_join a6_845 "conj" a6_846 a6_847
alignment_lift a6_844 "ex" a6_845
alignment_lift a6_843 "ex" a6_844
alignment_leaf a6_842
alignment_join a6_841 "conj" a6_842 a6_843
alignment_lift a6_840 "ex" a6_841
alignment_leaf a6_839
alignment_leaf a6_838
alignment_join a6_837 "conj" a6_838 a6_839
alignment_leaf a6_836
alignment_join a6_835 "conj" a6_836 a6_837
alignment_lift a6_834 "ex" a6_835
alignment_lift a6_833 "ex" a6_834
alignment_leaf a6_832
alignment_join a6_831 "conj" a6_832 a6_833
alignment_lift a6_830 "ex" a6_831
alignment_leaf a6_829
alignment_leaf a6_828
alignment_join a6_827 "conj" a6_828 a6_829
alignment_leaf a6_826
alignment_join a6_825 "conj" a6_826 a6_827
alignment_lift a6_824 "ex" a6_825
alignment_lift a6_823 "ex" a6_824
alignment_leaf a6_822
alignment_join a6_821 "conj" a6_822 a6_823
alignment_lift a6_820 "ex" a6_821
alignment_leaf a6_819
alignment_join a6_818 "conj" a6_819 a6_820
alignment_join a6_817 "allImp" a6_818 a6_830
alignment_lift a6_816 "all" a6_817
alignment_leaf a6_815
alignment_leaf a6_814
alignment_leaf a6_813
alignment_join a6_812 "conj" a6_813 a6_814
alignment_leaf a6_811
alignment_join a6_810 "conj" a6_811 a6_812
alignment_lift a6_809 "ex" a6_810
alignment_lift a6_808 "ex" a6_809
alignment_leaf a6_807
alignment_join a6_806 "conj" a6_807 a6_808
alignment_lift a6_805 "ex" a6_806
alignment_join a6_804 "allImp" a6_805 a6_815
alignment_lift a6_803 "all" a6_804
alignment_leaf a6_802
alignment_leaf a6_801
alignment_leaf a6_800
alignment_join a6_799 "conj" a6_800 a6_801
alignment_leaf a6_798
alignment_join a6_797 "conj" a6_798 a6_799
alignment_lift a6_796 "ex" a6_797
alignment_lift a6_795 "ex" a6_796
alignment_leaf a6_794
alignment_join a6_793 "conj" a6_794 a6_795
alignment_lift a6_792 "ex" a6_793
alignment_join a6_791 "allImp" a6_792 a6_802
alignment_leaf a6_790
alignment_leaf a6_789
alignment_join a6_788 "conj" a6_789 a6_790
alignment_leaf a6_787
alignment_join a6_786 "conj" a6_787 a6_788
alignment_lift a6_785 "ex" a6_786
alignment_lift a6_784 "ex" a6_785
alignment_leaf a6_783
alignment_join a6_782 "conj" a6_783 a6_784
alignment_lift a6_781 "ex" a6_782
alignment_join a6_780 "conj" a6_781 a6_791
alignment_lift a6_779 "ex" a6_780
alignment_leaf a6_778
alignment_join a6_777 "allImp" a6_778 a6_779
alignment_leaf a6_776
alignment_leaf a6_775
alignment_join a6_774 "conj" a6_775 a6_776
alignment_leaf a6_773
alignment_join a6_772 "conj" a6_773 a6_774
alignment_lift a6_771 "ex" a6_772
alignment_lift a6_770 "ex" a6_771
alignment_lift a6_769 "ex" a6_770
alignment_leaf a6_768
alignment_join a6_767 "conj" a6_768 a6_769
alignment_lift a6_766 "ex" a6_767
alignment_leaf a6_765
alignment_join a6_764 "allImp" a6_765 a6_766
alignment_join a6_763 "conj" a6_764 a6_777
alignment_join a6_762 "conj" a6_763 a6_803
alignment_join a6_761 "conj" a6_762 a6_816
alignment_join a6_760 "allImp" a6_761 a6_840
alignment_leaf a6_759
alignment_leaf a6_758
alignment_join a6_757 "conj" a6_758 a6_759
alignment_leaf a6_756
alignment_join a6_755 "conj" a6_756 a6_757
alignment_lift a6_754 "ex" a6_755
alignment_lift a6_753 "ex" a6_754
alignment_leaf a6_752
alignment_join a6_751 "conj" a6_752 a6_753
alignment_lift a6_750 "ex" a6_751
alignment_join a6_749 "iff" a6_750 a6_760
alignment_leaf a6_748
alignment_leaf a6_747
alignment_join a6_746 "conj" a6_747 a6_748
alignment_leaf a6_745
alignment_join a6_744 "conj" a6_745 a6_746
alignment_lift a6_743 "ex" a6_744
alignment_lift a6_742 "ex" a6_743
alignment_leaf a6_741
alignment_leaf a6_740
alignment_leaf a6_739
alignment_leaf a6_738
alignment_lift a6_737 "ex" a6_738
alignment_join a6_736 "conj" a6_737 a6_739
alignment_lift a6_735 "ex" a6_736
alignment_join a6_734 "conj" a6_735 a6_740
alignment_lift a6_733 "ex" a6_734
alignment_join a6_732 "conj" a6_733 a6_741
alignment_lift a6_731 "ex" a6_732
alignment_join a6_730 "conj" a6_731 a6_742
alignment_lift a6_729 "ex" a6_730
alignment_leaf a6_728
alignment_leaf a6_727
alignment_join a6_726 "conj" a6_727 a6_728
alignment_leaf a6_725
alignment_join a6_724 "conj" a6_725 a6_726
alignment_lift a6_723 "ex" a6_724
alignment_lift a6_722 "ex" a6_723
alignment_join a6_721 "conj" a6_722 a6_729
alignment_lift a6_720 "ex" a6_721
alignment_leaf a6_719
alignment_join a6_718 "conj" a6_719 a6_720
alignment_leaf a6_717
alignment_join a6_716 "conj" a6_717 a6_718
alignment_join a6_715 "allImp" a6_716 a6_749
alignment_lift a6_714 "all" a6_715
alignment_lift a6_713 "all" a6_714
alignment_leaf a6_712
alignment_leaf a6_711
alignment_join a6_710 "conj" a6_711 a6_712
alignment_leaf a6_709
alignment_join a6_708 "conj" a6_709 a6_710
alignment_lift a6_707 "ex" a6_708
alignment_lift a6_706 "ex" a6_707
alignment_leaf a6_705
alignment_join a6_704 "conj" a6_705 a6_706
alignment_lift a6_703 "ex" a6_704
alignment_leaf a6_702
alignment_leaf a6_701
alignment_join a6_700 "conj" a6_701 a6_702
alignment_leaf a6_699
alignment_join a6_698 "conj" a6_699 a6_700
alignment_lift a6_697 "ex" a6_698
alignment_lift a6_696 "ex" a6_697
alignment_leaf a6_695
alignment_join a6_694 "conj" a6_695 a6_696
alignment_lift a6_693 "ex" a6_694
alignment_join a6_692 "imp" a6_693 a6_703
alignment_leaf a6_691
alignment_leaf a6_690
alignment_join a6_689 "conj" a6_690 a6_691
alignment_leaf a6_688
alignment_join a6_687 "conj" a6_688 a6_689
alignment_lift a6_686 "ex" a6_687
alignment_lift a6_685 "ex" a6_686
alignment_leaf a6_684
alignment_join a6_683 "conj" a6_684 a6_685
alignment_lift a6_682 "ex" a6_683
alignment_join a6_681 "iff" a6_682 a6_692
alignment_leaf a6_680
alignment_leaf a6_679
alignment_join a6_678 "conj" a6_679 a6_680
alignment_leaf a6_677
alignment_join a6_676 "conj" a6_677 a6_678
alignment_lift a6_675 "ex" a6_676
alignment_lift a6_674 "ex" a6_675
alignment_leaf a6_673
alignment_leaf a6_672
alignment_leaf a6_671
alignment_lift a6_670 "ex" a6_671
alignment_join a6_669 "conj" a6_670 a6_672
alignment_lift a6_668 "ex" a6_669
alignment_join a6_667 "conj" a6_668 a6_673
alignment_lift a6_666 "ex" a6_667
alignment_join a6_665 "conj" a6_666 a6_674
alignment_lift a6_664 "ex" a6_665
alignment_leaf a6_663
alignment_leaf a6_662
alignment_join a6_661 "conj" a6_662 a6_663
alignment_leaf a6_660
alignment_join a6_659 "conj" a6_660 a6_661
alignment_lift a6_658 "ex" a6_659
alignment_lift a6_657 "ex" a6_658
alignment_join a6_656 "conj" a6_657 a6_664
alignment_lift a6_655 "ex" a6_656
alignment_leaf a6_654
alignment_join a6_653 "conj" a6_654 a6_655
alignment_leaf a6_652
alignment_join a6_651 "conj" a6_652 a6_653
alignment_join a6_650 "allImp" a6_651 a6_681
alignment_lift a6_649 "all" a6_650
alignment_lift a6_648 "all" a6_649
alignment_join a6_647 "conj" a6_648 a6_713
alignment_leaf a6_646
alignment_leaf a6_645
alignment_join a6_644 "conj" a6_645 a6_646
alignment_leaf a6_643
alignment_join a6_642 "conj" a6_643 a6_644
alignment_lift a6_641 "ex" a6_642
alignment_lift a6_640 "ex" a6_641
alignment_leaf a6_639
alignment_join a6_638 "conj" a6_639 a6_640
alignment_lift a6_637 "ex" a6_638
alignment_lift a6_636 "neg" a6_637
alignment_leaf a6_635
alignment_leaf a6_634
alignment_join a6_633 "conj" a6_634 a6_635
alignment_leaf a6_632
alignment_join a6_631 "conj" a6_632 a6_633
alignment_lift a6_630 "ex" a6_631
alignment_lift a6_629 "ex" a6_630
alignment_leaf a6_628
alignment_join a6_627 "conj" a6_628 a6_629
alignment_lift a6_626 "ex" a6_627
alignment_join a6_625 "iff" a6_626 a6_636
alignment_leaf a6_624
alignment_leaf a6_623
alignment_join a6_622 "conj" a6_623 a6_624
alignment_leaf a6_621
alignment_join a6_620 "conj" a6_621 a6_622
alignment_lift a6_619 "ex" a6_620
alignment_lift a6_618 "ex" a6_619
alignment_leaf a6_617
alignment_leaf a6_616
alignment_lift a6_615 "ex" a6_616
alignment_join a6_614 "conj" a6_615 a6_617
alignment_lift a6_613 "ex" a6_614
alignment_join a6_612 "conj" a6_613 a6_618
alignment_lift a6_611 "ex" a6_612
alignment_leaf a6_610
alignment_join a6_609 "conj" a6_610 a6_611
alignment_join a6_608 "allImp" a6_609 a6_625
alignment_lift a6_607 "all" a6_608
alignment_join a6_606 "conj" a6_607 a6_647
alignment_leaf a6_605
alignment_leaf a6_604
alignment_leaf a6_603
alignment_join a6_602 "conj" a6_603 a6_604
alignment_leaf a6_601
alignment_join a6_600 "conj" a6_601 a6_602
alignment_lift a6_599 "ex" a6_600
alignment_lift a6_598 "ex" a6_599
alignment_leaf a6_597
alignment_join a6_596 "conj" a6_597 a6_598
alignment_lift a6_595 "ex" a6_596
alignment_join a6_594 "conj" a6_595 a6_605
alignment_leaf a6_593
alignment_leaf a6_592
alignment_join a6_591 "conj" a6_592 a6_593
alignment_leaf a6_590
alignment_join a6_589 "conj" a6_590 a6_591
alignment_lift a6_588 "ex" a6_589
alignment_lift a6_587 "ex" a6_588
alignment_leaf a6_586
alignment_join a6_585 "conj" a6_586 a6_587
alignment_lift a6_584 "ex" a6_585
alignment_join a6_583 "conj" a6_584 a6_594
alignment_lift a6_582 "ex" a6_583
alignment_lift a6_581 "ex" a6_582
alignment_leaf a6_580
alignment_leaf a6_579
alignment_join a6_578 "conj" a6_579 a6_580
alignment_leaf a6_577
alignment_join a6_576 "conj" a6_577 a6_578
alignment_lift a6_575 "ex" a6_576
alignment_lift a6_574 "ex" a6_575
alignment_leaf a6_573
alignment_join a6_572 "conj" a6_573 a6_574
alignment_lift a6_571 "ex" a6_572
alignment_join a6_570 "iff" a6_571 a6_581
alignment_leaf a6_569
alignment_leaf a6_568
alignment_join a6_567 "conj" a6_568 a6_569
alignment_leaf a6_566
alignment_join a6_565 "conj" a6_566 a6_567
alignment_lift a6_564 "ex" a6_565
alignment_lift a6_563 "ex" a6_564
alignment_leaf a6_562
alignment_lift a6_561 "ex" a6_562
alignment_join a6_560 "conj" a6_561 a6_563
alignment_lift a6_559 "ex" a6_560
alignment_leaf a6_558
alignment_leaf a6_557
alignment_join a6_556 "conj" a6_557 a6_558
alignment_leaf a6_555
alignment_join a6_554 "conj" a6_555 a6_556
alignment_lift a6_553 "ex" a6_554
alignment_lift a6_552 "ex" a6_553
alignment_join a6_551 "conj" a6_552 a6_559
alignment_lift a6_550 "ex" a6_551
alignment_leaf a6_549
alignment_join a6_548 "conj" a6_549 a6_550
alignment_leaf a6_547
alignment_join a6_546 "conj" a6_547 a6_548
alignment_join a6_545 "allImp" a6_546 a6_570
alignment_lift a6_544 "all" a6_545
alignment_lift a6_543 "all" a6_544
alignment_join a6_542 "conj" a6_543 a6_606
alignment_leaf a6_541
alignment_leaf a6_540
alignment_leaf a6_539
alignment_join a6_538 "conj" a6_539 a6_540
alignment_leaf a6_537
alignment_join a6_536 "conj" a6_537 a6_538
alignment_lift a6_535 "ex" a6_536
alignment_lift a6_534 "ex" a6_535
alignment_leaf a6_533
alignment_join a6_532 "conj" a6_533 a6_534
alignment_lift a6_531 "ex" a6_532
alignment_join a6_530 "conj" a6_531 a6_541
alignment_leaf a6_529
alignment_leaf a6_528
alignment_join a6_527 "conj" a6_528 a6_529
alignment_leaf a6_526
alignment_join a6_525 "conj" a6_526 a6_527
alignment_lift a6_524 "ex" a6_525
alignment_lift a6_523 "ex" a6_524
alignment_leaf a6_522
alignment_join a6_521 "conj" a6_522 a6_523
alignment_lift a6_520 "ex" a6_521
alignment_join a6_519 "conj" a6_520 a6_530
alignment_lift a6_518 "ex" a6_519
alignment_lift a6_517 "ex" a6_518
alignment_leaf a6_516
alignment_leaf a6_515
alignment_join a6_514 "conj" a6_515 a6_516
alignment_leaf a6_513
alignment_join a6_512 "conj" a6_513 a6_514
alignment_lift a6_511 "ex" a6_512
alignment_lift a6_510 "ex" a6_511
alignment_leaf a6_509
alignment_join a6_508 "conj" a6_509 a6_510
alignment_lift a6_507 "ex" a6_508
alignment_join a6_506 "iff" a6_507 a6_517
alignment_leaf a6_505
alignment_leaf a6_504
alignment_join a6_503 "conj" a6_504 a6_505
alignment_leaf a6_502
alignment_join a6_501 "conj" a6_502 a6_503
alignment_lift a6_500 "ex" a6_501
alignment_lift a6_499 "ex" a6_500
alignment_leaf a6_498
alignment_join a6_497 "conj" a6_498 a6_499
alignment_lift a6_496 "ex" a6_497
alignment_leaf a6_495
alignment_leaf a6_494
alignment_join a6_493 "conj" a6_494 a6_495
alignment_leaf a6_492
alignment_join a6_491 "conj" a6_492 a6_493
alignment_lift a6_490 "ex" a6_491
alignment_lift a6_489 "ex" a6_490
alignment_join a6_488 "conj" a6_489 a6_496
alignment_lift a6_487 "ex" a6_488
alignment_leaf a6_486
alignment_join a6_485 "conj" a6_486 a6_487
alignment_leaf a6_484
alignment_join a6_483 "conj" a6_484 a6_485
alignment_join a6_482 "allImp" a6_483 a6_506
alignment_lift a6_481 "all" a6_482
alignment_lift a6_480 "all" a6_481
alignment_join a6_479 "conj" a6_480 a6_542
alignment_leaf a6_478
alignment_leaf a6_477
alignment_leaf a6_476
alignment_join a6_475 "conj" a6_476 a6_477
alignment_leaf a6_474
alignment_join a6_473 "conj" a6_474 a6_475
alignment_lift a6_472 "ex" a6_473
alignment_lift a6_471 "ex" a6_472
alignment_leaf a6_470
alignment_join a6_469 "conj" a6_470 a6_471
alignment_lift a6_468 "ex" a6_469
alignment_join a6_467 "allImp" a6_468 a6_478
alignment_lift a6_466 "all" a6_467
alignment_leaf a6_465
alignment_leaf a6_464
alignment_leaf a6_463
alignment_join a6_462 "conj" a6_463 a6_464
alignment_leaf a6_461
alignment_join a6_460 "conj" a6_461 a6_462
alignment_lift a6_459 "ex" a6_460
alignment_lift a6_458 "ex" a6_459
alignment_leaf a6_457
alignment_join a6_456 "conj" a6_457 a6_458
alignment_lift a6_455 "ex" a6_456
alignment_join a6_454 "allImp" a6_455 a6_465
alignment_leaf a6_453
alignment_leaf a6_452
alignment_join a6_451 "conj" a6_452 a6_453
alignment_leaf a6_450
alignment_join a6_449 "conj" a6_450 a6_451
alignment_lift a6_448 "ex" a6_449
alignment_lift a6_447 "ex" a6_448
alignment_leaf a6_446
alignment_join a6_445 "conj" a6_446 a6_447
alignment_lift a6_444 "ex" a6_445
alignment_join a6_443 "conj" a6_444 a6_454
alignment_lift a6_442 "ex" a6_443
alignment_leaf a6_441
alignment_join a6_440 "allImp" a6_441 a6_442
alignment_leaf a6_439
alignment_leaf a6_438
alignment_join a6_437 "conj" a6_438 a6_439
alignment_leaf a6_436
alignment_join a6_435 "conj" a6_436 a6_437
alignment_lift a6_434 "ex" a6_435
alignment_lift a6_433 "ex" a6_434
alignment_lift a6_432 "ex" a6_433
alignment_leaf a6_431
alignment_join a6_430 "conj" a6_431 a6_432
alignment_lift a6_429 "ex" a6_430
alignment_leaf a6_428
alignment_join a6_427 "allImp" a6_428 a6_429
alignment_join a6_426 "conj" a6_427 a6_440
alignment_join a6_425 "conj" a6_426 a6_466
alignment_join a6_424 "allImp" a6_425 a6_479
alignment_leaf a6_423
alignment_leaf a6_422
alignment_join a6_421 "conj" a6_422 a6_423
alignment_leaf a6_420
alignment_join a6_419 "conj" a6_420 a6_421
alignment_lift a6_418 "ex" a6_419
alignment_lift a6_417 "ex" a6_418
alignment_leaf a6_416
alignment_leaf a6_415
alignment_leaf a6_414
alignment_join a6_413 "conj" a6_414 a6_415
alignment_leaf a6_412
alignment_join a6_411 "conj" a6_412 a6_413
alignment_lift a6_410 "ex" a6_411
alignment_lift a6_409 "ex" a6_410
alignment_leaf a6_408
alignment_join a6_407 "conj" a6_408 a6_409
alignment_lift a6_406 "ex" a6_407
alignment_join a6_405 "allImp" a6_406 a6_416
alignment_lift a6_404 "all" a6_405
alignment_leaf a6_403
alignment_leaf a6_402
alignment_leaf a6_401
alignment_join a6_400 "conj" a6_401 a6_402
alignment_leaf a6_399
alignment_join a6_398 "conj" a6_399 a6_400
alignment_lift a6_397 "ex" a6_398
alignment_lift a6_396 "ex" a6_397
alignment_leaf a6_395
alignment_join a6_394 "conj" a6_395 a6_396
alignment_lift a6_393 "ex" a6_394
alignment_join a6_392 "allImp" a6_393 a6_403
alignment_leaf a6_391
alignment_leaf a6_390
alignment_join a6_389 "conj" a6_390 a6_391
alignment_leaf a6_388
alignment_join a6_387 "conj" a6_388 a6_389
alignment_lift a6_386 "ex" a6_387
alignment_lift a6_385 "ex" a6_386
alignment_leaf a6_384
alignment_join a6_383 "conj" a6_384 a6_385
alignment_lift a6_382 "ex" a6_383
alignment_join a6_381 "conj" a6_382 a6_392
alignment_lift a6_380 "ex" a6_381
alignment_leaf a6_379
alignment_join a6_378 "allImp" a6_379 a6_380
alignment_leaf a6_377
alignment_leaf a6_376
alignment_join a6_375 "conj" a6_376 a6_377
alignment_leaf a6_374
alignment_join a6_373 "conj" a6_374 a6_375
alignment_lift a6_372 "ex" a6_373
alignment_lift a6_371 "ex" a6_372
alignment_lift a6_370 "ex" a6_371
alignment_leaf a6_369
alignment_join a6_368 "conj" a6_369 a6_370
alignment_lift a6_367 "ex" a6_368
alignment_leaf a6_366
alignment_join a6_365 "allImp" a6_366 a6_367
alignment_join a6_364 "conj" a6_365 a6_378
alignment_join a6_363 "conj" a6_364 a6_404
alignment_join a6_362 "conj" a6_363 a6_417
alignment_lift a6_361 "ex" a6_362
alignment_leaf a6_360
alignment_join a6_359 "conj" a6_360 a6_361
alignment_lift a6_358 "ex" a6_359
alignment_leaf a6_357
alignment_join a6_356 "allImp" a6_357 a6_358
alignment_join a6_355 "conj" a6_356 a6_424
alignment_join a6_354 "conj" a6_355 a6_850
alignment_leaf a6_353
alignment_leaf a6_352
alignment_leaf a6_351
alignment_leaf a6_350
alignment_join a6_349 "conj" a6_350 a6_351
alignment_leaf a6_348
alignment_join a6_347 "conj" a6_348 a6_349
alignment_lift a6_346 "ex" a6_347
alignment_lift a6_345 "ex" a6_346
alignment_leaf a6_344
alignment_leaf a6_343
alignment_leaf a6_342
alignment_leaf a6_341
alignment_lift a6_340 "ex" a6_341
alignment_join a6_339 "conj" a6_340 a6_342
alignment_lift a6_338 "ex" a6_339
alignment_join a6_337 "conj" a6_338 a6_343
alignment_lift a6_336 "ex" a6_337
alignment_join a6_335 "conj" a6_336 a6_344
alignment_lift a6_334 "ex" a6_335
alignment_join a6_333 "conj" a6_334 a6_345
alignment_lift a6_332 "ex" a6_333
alignment_leaf a6_331
alignment_leaf a6_330
alignment_join a6_329 "conj" a6_330 a6_331
alignment_leaf a6_328
alignment_join a6_327 "conj" a6_328 a6_329
alignment_lift a6_326 "ex" a6_327
alignment_lift a6_325 "ex" a6_326
alignment_join a6_324 "conj" a6_325 a6_332
alignment_lift a6_323 "ex" a6_324
alignment_leaf a6_322
alignment_join a6_321 "conj" a6_322 a6_323
alignment_leaf a6_320
alignment_join a6_319 "conj" a6_320 a6_321
alignment_join a6_318 "allImp" a6_319 a6_352
alignment_lift a6_317 "all" a6_318
alignment_lift a6_316 "all" a6_317
alignment_leaf a6_315
alignment_leaf a6_314
alignment_leaf a6_313
alignment_join a6_312 "conj" a6_313 a6_314
alignment_leaf a6_311
alignment_join a6_310 "conj" a6_311 a6_312
alignment_lift a6_309 "ex" a6_310
alignment_lift a6_308 "ex" a6_309
alignment_leaf a6_307
alignment_leaf a6_306
alignment_leaf a6_305
alignment_lift a6_304 "ex" a6_305
alignment_join a6_303 "conj" a6_304 a6_306
alignment_lift a6_302 "ex" a6_303
alignment_join a6_301 "conj" a6_302 a6_307
alignment_lift a6_300 "ex" a6_301
alignment_join a6_299 "conj" a6_300 a6_308
alignment_lift a6_298 "ex" a6_299
alignment_leaf a6_297
alignment_leaf a6_296
alignment_join a6_295 "conj" a6_296 a6_297
alignment_leaf a6_294
alignment_join a6_293 "conj" a6_294 a6_295
alignment_lift a6_292 "ex" a6_293
alignment_lift a6_291 "ex" a6_292
alignment_join a6_290 "conj" a6_291 a6_298
alignment_lift a6_289 "ex" a6_290
alignment_leaf a6_288
alignment_join a6_287 "conj" a6_288 a6_289
alignment_leaf a6_286
alignment_join a6_285 "conj" a6_286 a6_287
alignment_join a6_284 "allImp" a6_285 a6_315
alignment_lift a6_283 "all" a6_284
alignment_lift a6_282 "all" a6_283
alignment_join a6_281 "conj" a6_282 a6_316
alignment_leaf a6_280
alignment_leaf a6_279
alignment_leaf a6_278
alignment_join a6_277 "conj" a6_278 a6_279
alignment_leaf a6_276
alignment_join a6_275 "conj" a6_276 a6_277
alignment_lift a6_274 "ex" a6_275
alignment_lift a6_273 "ex" a6_274
alignment_leaf a6_272
alignment_leaf a6_271
alignment_lift a6_270 "ex" a6_271
alignment_join a6_269 "conj" a6_270 a6_272
alignment_lift a6_268 "ex" a6_269
alignment_join a6_267 "conj" a6_268 a6_273
alignment_lift a6_266 "ex" a6_267
alignment_leaf a6_265
alignment_join a6_264 "conj" a6_265 a6_266
alignment_join a6_263 "allImp" a6_264 a6_280
alignment_lift a6_262 "all" a6_263
alignment_join a6_261 "conj" a6_262 a6_281
alignment_leaf a6_260
alignment_leaf a6_259
alignment_leaf a6_258
alignment_join a6_257 "conj" a6_258 a6_259
alignment_leaf a6_256
alignment_join a6_255 "conj" a6_256 a6_257
alignment_lift a6_254 "ex" a6_255
alignment_lift a6_253 "ex" a6_254
alignment_leaf a6_252
alignment_lift a6_251 "ex" a6_252
alignment_join a6_250 "conj" a6_251 a6_253
alignment_lift a6_249 "ex" a6_250
alignment_leaf a6_248
alignment_leaf a6_247
alignment_join a6_246 "conj" a6_247 a6_248
alignment_leaf a6_245
alignment_join a6_244 "conj" a6_245 a6_246
alignment_lift a6_243 "ex" a6_244
alignment_lift a6_242 "ex" a6_243
alignment_join a6_241 "conj" a6_242 a6_249
alignment_lift a6_240 "ex" a6_241
alignment_leaf a6_239
alignment_leaf a6_238
alignment_join a6_237 "conj" a6_238 a6_239
alignment_leaf a6_236
alignment_join a6_235 "conj" a6_236 a6_237
alignment_lift a6_234 "ex" a6_235
alignment_lift a6_233 "ex" a6_234
alignment_leaf a6_232
alignment_join a6_231 "conj" a6_232 a6_233
alignment_lift a6_230 "ex" a6_231
alignment_leaf a6_229
alignment_leaf a6_228
alignment_join a6_227 "conj" a6_228 a6_229
alignment_leaf a6_226
alignment_join a6_225 "conj" a6_226 a6_227
alignment_lift a6_224 "ex" a6_225
alignment_lift a6_223 "ex" a6_224
alignment_join a6_222 "conj" a6_223 a6_230
alignment_lift a6_221 "ex" a6_222
alignment_lift a6_220 "neg" a6_221
alignment_join a6_219 "imp" a6_220 a6_240
alignment_leaf a6_218
alignment_join a6_217 "conj" a6_218 a6_219
alignment_leaf a6_216
alignment_join a6_215 "conj" a6_216 a6_217
alignment_join a6_214 "allImp" a6_215 a6_260
alignment_lift a6_213 "all" a6_214
alignment_lift a6_212 "all" a6_213
alignment_join a6_211 "conj" a6_212 a6_261
alignment_join a6_210 "allImp" a6_211 a6_353
alignment_leaf a6_209
alignment_leaf a6_208
alignment_leaf a6_207
alignment_join a6_206 "conj" a6_207 a6_208
alignment_leaf a6_205
alignment_join a6_204 "conj" a6_205 a6_206
alignment_lift a6_203 "ex" a6_204
alignment_lift a6_202 "ex" a6_203
alignment_leaf a6_201
alignment_leaf a6_200
alignment_leaf a6_199
alignment_leaf a6_198
alignment_lift a6_197 "ex" a6_198
alignment_join a6_196 "conj" a6_197 a6_199
alignment_lift a6_195 "ex" a6_196
alignment_join a6_194 "conj" a6_195 a6_200
alignment_lift a6_193 "ex" a6_194
alignment_join a6_192 "conj" a6_193 a6_201
alignment_lift a6_191 "ex" a6_192
alignment_join a6_190 "conj" a6_191 a6_202
alignment_lift a6_189 "ex" a6_190
alignment_leaf a6_188
alignment_leaf a6_187
alignment_join a6_186 "conj" a6_187 a6_188
alignment_leaf a6_185
alignment_join a6_184 "conj" a6_185 a6_186
alignment_lift a6_183 "ex" a6_184
alignment_lift a6_182 "ex" a6_183
alignment_join a6_181 "conj" a6_182 a6_189
alignment_lift a6_180 "ex" a6_181
alignment_leaf a6_179
alignment_join a6_178 "conj" a6_179 a6_180
alignment_leaf a6_177
alignment_join a6_176 "conj" a6_177 a6_178
alignment_join a6_175 "allImp" a6_176 a6_209
alignment_lift a6_174 "all" a6_175
alignment_lift a6_173 "all" a6_174
alignment_leaf a6_172
alignment_leaf a6_171
alignment_leaf a6_170
alignment_join a6_169 "conj" a6_170 a6_171
alignment_leaf a6_168
alignment_join a6_167 "conj" a6_168 a6_169
alignment_lift a6_166 "ex" a6_167
alignment_lift a6_165 "ex" a6_166
alignment_leaf a6_164
alignment_leaf a6_163
alignment_leaf a6_162
alignment_lift a6_161 "ex" a6_162
alignment_join a6_160 "conj" a6_161 a6_163
alignment_lift a6_159 "ex" a6_160
alignment_join a6_158 "conj" a6_159 a6_164
alignment_lift a6_157 "ex" a6_158
alignment_join a6_156 "conj" a6_157 a6_165
alignment_lift a6_155 "ex" a6_156
alignment_leaf a6_154
alignment_leaf a6_153
alignment_join a6_152 "conj" a6_153 a6_154
alignment_leaf a6_151
alignment_join a6_150 "conj" a6_151 a6_152
alignment_lift a6_149 "ex" a6_150
alignment_lift a6_148 "ex" a6_149
alignment_join a6_147 "conj" a6_148 a6_155
alignment_lift a6_146 "ex" a6_147
alignment_leaf a6_145
alignment_join a6_144 "conj" a6_145 a6_146
alignment_leaf a6_143
alignment_join a6_142 "conj" a6_143 a6_144
alignment_join a6_141 "allImp" a6_142 a6_172
alignment_lift a6_140 "all" a6_141
alignment_lift a6_139 "all" a6_140
alignment_join a6_138 "conj" a6_139 a6_173
alignment_leaf a6_137
alignment_leaf a6_136
alignment_leaf a6_135
alignment_join a6_134 "conj" a6_135 a6_136
alignment_leaf a6_133
alignment_join a6_132 "conj" a6_133 a6_134
alignment_lift a6_131 "ex" a6_132
alignment_lift a6_130 "ex" a6_131
alignment_leaf a6_129
alignment_leaf a6_128
alignment_lift a6_127 "ex" a6_128
alignment_join a6_126 "conj" a6_127 a6_129
alignment_lift a6_125 "ex" a6_126
alignment_join a6_124 "conj" a6_125 a6_130
alignment_lift a6_123 "ex" a6_124
alignment_leaf a6_122
alignment_join a6_121 "conj" a6_122 a6_123
alignment_join a6_120 "allImp" a6_121 a6_137
alignment_lift a6_119 "all" a6_120
alignment_join a6_118 "conj" a6_119 a6_138
alignment_leaf a6_117
alignment_leaf a6_116
alignment_leaf a6_115
alignment_join a6_114 "conj" a6_115 a6_116
alignment_leaf a6_113
alignment_join a6_112 "conj" a6_113 a6_114
alignment_lift a6_111 "ex" a6_112
alignment_lift a6_110 "ex" a6_111
alignment_leaf a6_109
alignment_lift a6_108 "ex" a6_109
alignment_join a6_107 "conj" a6_108 a6_110
alignment_lift a6_106 "ex" a6_107
alignment_leaf a6_105
alignment_leaf a6_104
alignment_join a6_103 "conj" a6_104 a6_105
alignment_leaf a6_102
alignment_join a6_101 "conj" a6_102 a6_103
alignment_lift a6_100 "ex" a6_101
alignment_lift a6_99 "ex" a6_100
alignment_join a6_98 "conj" a6_99 a6_106
alignment_lift a6_97 "ex" a6_98
alignment_leaf a6_96
alignment_leaf a6_95
alignment_join a6_94 "conj" a6_95 a6_96
alignment_leaf a6_93
alignment_join a6_92 "conj" a6_93 a6_94
alignment_lift a6_91 "ex" a6_92
alignment_lift a6_90 "ex" a6_91
alignment_leaf a6_89
alignment_join a6_88 "conj" a6_89 a6_90
alignment_lift a6_87 "ex" a6_88
alignment_leaf a6_86
alignment_leaf a6_85
alignment_join a6_84 "conj" a6_85 a6_86
alignment_leaf a6_83
alignment_join a6_82 "conj" a6_83 a6_84
alignment_lift a6_81 "ex" a6_82
alignment_lift a6_80 "ex" a6_81
alignment_join a6_79 "conj" a6_80 a6_87
alignment_lift a6_78 "ex" a6_79
alignment_lift a6_77 "neg" a6_78
alignment_join a6_76 "imp" a6_77 a6_97
alignment_leaf a6_75
alignment_join a6_74 "conj" a6_75 a6_76
alignment_leaf a6_73
alignment_join a6_72 "conj" a6_73 a6_74
alignment_join a6_71 "allImp" a6_72 a6_117
alignment_lift a6_70 "all" a6_71
alignment_lift a6_69 "all" a6_70
alignment_join a6_68 "conj" a6_69 a6_118
alignment_join a6_67 "conj" a6_68 a6_210
alignment_join a6_66 "conj" a6_67 a6_354
alignment_lift a6_65 "ex" a6_66
alignment_lift a6_64 "ex" a6_65
alignment_lift a6_63 "ex" a6_64
alignment_leaf a6_62
alignment_leaf a6_61
alignment_leaf a6_60
alignment_join a6_59 "allImp" a6_60 a6_61
alignment_leaf a6_58
alignment_join a6_57 "conj" a6_58 a6_59
alignment_join a6_56 "allImp" a6_57 a6_62
alignment_join a6_55 "allImp" a6_56 a6_63
alignment_leaf a6_54
alignment_leaf a6_53
alignment_leaf a6_52
alignment_join a6_51 "conj" a6_52 a6_53
alignment_leaf a6_50
alignment_join a6_49 "conj" a6_50 a6_51
alignment_lift a6_48 "ex" a6_49
alignment_lift a6_47 "ex" a6_48
alignment_leaf a6_46
alignment_join a6_45 "conj" a6_46 a6_47
alignment_lift a6_44 "ex" a6_45
alignment_join a6_43 "allImp" a6_44 a6_54
alignment_lift a6_42 "all" a6_43
alignment_leaf a6_41
alignment_leaf a6_40
alignment_leaf a6_39
alignment_join a6_38 "conj" a6_39 a6_40
alignment_leaf a6_37
alignment_join a6_36 "conj" a6_37 a6_38
alignment_lift a6_35 "ex" a6_36
alignment_lift a6_34 "ex" a6_35
alignment_leaf a6_33
alignment_join a6_32 "conj" a6_33 a6_34
alignment_lift a6_31 "ex" a6_32
alignment_join a6_30 "allImp" a6_31 a6_41
alignment_leaf a6_29
alignment_leaf a6_28
alignment_join a6_27 "conj" a6_28 a6_29
alignment_leaf a6_26
alignment_join a6_25 "conj" a6_26 a6_27
alignment_lift a6_24 "ex" a6_25
alignment_lift a6_23 "ex" a6_24
alignment_leaf a6_22
alignment_join a6_21 "conj" a6_22 a6_23
alignment_lift a6_20 "ex" a6_21
alignment_join a6_19 "conj" a6_20 a6_30
alignment_lift a6_18 "ex" a6_19
alignment_leaf a6_17
alignment_join a6_16 "allImp" a6_17 a6_18
alignment_leaf a6_15
alignment_leaf a6_14
alignment_join a6_13 "conj" a6_14 a6_15
alignment_leaf a6_12
alignment_join a6_11 "conj" a6_12 a6_13
alignment_lift a6_10 "ex" a6_11
alignment_lift a6_9 "ex" a6_10
alignment_lift a6_8 "ex" a6_9
alignment_leaf a6_7
alignment_join a6_6 "conj" a6_7 a6_8
alignment_lift a6_5 "ex" a6_6
alignment_leaf a6_4
alignment_join a6_3 "allImp" a6_4 a6_5
alignment_join a6_2 "conj" a6_3 a6_16
alignment_join a6_1 "conj" a6_2 a6_42
alignment_join a6_0 "conj" a6_1 a6_55
private theorem elementSame :
    indices leftD (elementNormal 6 5 3 4) = indices rightD rightElement :=
  a6_0_same


private theorem dataSame : indices leftD structures = indices rightD rightData := by
  change indices leftD (conj (fromB (levelAt 6 1 3))
    (conj (fromB (levelAt 6 2 4))
      (conj (fromB (elementaryAt 6 5 3 4)) (fromB (criticalAt 6 5 1 0))))) = _
  rw [readLevelNormal,readLevelNormal,readElementNormal,readCriticalNormal]
  exact joined domainSame (joined targetSame (joined elementSame chainSame))

theorem identical : indices id aligned = indices id (fromB Reify.matrix) := by
  rw [exactRight]
  change indices id (ex 3 (ex 1 (ex 2
    (conj (fromB (omegaAt 4 3)) (conj (fromB (limitAt 1 3))
      (conj (fromB (limitAt 2 3)) (conj (mem 3 1)
        (conj (mem 1 2) (ex 3 (ex 4 (ex 5 structures))))))))))) = _
  rw [readOmegaNormal,readLimitNormal,readLimitNormal]
  have h : indices leftH (ex 3 (ex 4 (ex 5 structures))) =
      indices rightH (ex 4 (ex 5 (ex 6 rightData))) :=
    closed3 3 4 5 4 5 6 dataSame
  have w : indices leftH (mem 3 1) = indices rightH (mem 1 2) := rfl
  have l : indices leftH (mem 1 2) = indices rightH (mem 2 3) := rfl
  exact closed3 3 1 2 1 2 3
    (joined omegaSame (joined lowSame (joined highSame (joined w (joined l h)))))


def «renaming» : Arrow aligned (fromB Reify.matrix) := Index.sound identical

private def hypotheses : Seq OpenB.context OpenB.heights := by
  have h0 : Seq OpenB.context OpenB.critical := Seq.top
  have h1 : Seq OpenB.context OpenB.start := Seq.top.weak
  have h2 : Seq OpenB.context OpenB.zeroIndex := Seq.top.weak.weak
  have h3 : Seq OpenB.context OpenB.iteration := Seq.top.weak.weak.weak
  have h4 : Seq OpenB.context OpenB.sequenceMap := Seq.top.weak.weak.weak.weak
  have h5 : Seq OpenB.context OpenB.sequenceDomain := Seq.top.weak.weak.weak.weak.weak
  have h6 : Seq OpenB.context OpenB.elementary := Seq.top.weak.weak.weak.weak.weak.weak
  have h7 : Seq OpenB.context OpenB.targetStage := Seq.top.weak.weak.weak.weak.weak.weak.weak
  have h8 : Seq OpenB.context OpenB.domainStage := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak
  have h9 : Seq OpenB.context OpenB.increasing := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak
  have h10 : Seq OpenB.context OpenB.aboveω := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
  have h11 : Seq OpenB.context OpenB.high := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
  have h12 : Seq OpenB.context OpenB.low := Seq.top.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak.weak
  have start : Seq OpenB.context OpenB.initial := h2.pair (h1.pair h0)
  have c : Seq OpenB.context OpenB.chain :=
    h5.pair (h4.pair ((Seq.witness 8 (Seq.witness 9 start)).pair h3))
  have data : Seq OpenB.context OpenB.structureData :=
    h8.pair (h7.pair (h6.pair (Seq.witness 6 (Seq.witness 7 c))))
  exact h12.pair (h11.pair (h10.pair (h9.pair
    (Seq.witness 3 (Seq.witness 4 (Seq.witness 5 data))))))

def named : Seq OpenB.context (fromB Reify.matrix) :=
  (Seq.mp.liftTree «renaming»).mp
    ((Seq.mp.liftTree (fromHeights elementary).intro.proof).mp hypotheses)

theorem wholeShape :
    fromB Reify.whole = conj Natural.original (fromB Reify.matrix) := rfl

def direct : Tree (imp (fromB B.embedding.body) (fromB Reify.whole)) := by
  rw [Body.split,wholeShape]
  exact both Natural.towardsOriginal (follow alignedWitness «renaming»)

def tape : B.Tape := (compile direct).val

theorem tape_check : B.check .zf tape (.imp B.embedding.body Reify.whole) = true := by
  have h : B.check .zf tape
      (toB (imp (fromB B.embedding.body) (fromB Reify.whole))) = true :=
    (compile direct).property
  simpa only [toB,roundtrip] using h

open LTF.A.Model LTF.I.Direct
open Laver.Arith (Proof)

theorem body {M : Type} [Ops M] [IsPA M] :
    Implies (num B.embedding.body.code : M) Source.embeddingCode :=
  Body.lift Reify.whole_code tape_check

theorem retainAll_PA :
    Proof [] (.imp independent.proof (.ex (A.Outer.bin prfTE (.var 0) (.var 1)))) := by
  apply close_five
  intro D ops pa ρ
  rw [sat]
  intro proof
  obtain ⟨p,_,_,hp⟩ := retain body ρ proof
  rw [sat_ex]
  refine ⟨p,?_⟩
  rw [binary]
  exact hp

#check named
#check tape_check
#check body
#check retainAll_PA
#print axioms identical
#print axioms named
#print axioms tape_check
#print axioms body
#print axioms retainAll_PA

end LTF.B.FromTape.Body.Witness
