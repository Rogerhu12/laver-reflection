import LTF.EXPORT.SharedFormulaAssembly
import LTF.EXPORT.SharedTermFacts
import LTF.EXPORT.SharedCopies

/-! Concrete proof data for the fixed LT matrix. Every Boolean certificate
below checks finite syntax: names, capture avoidance or bound-name indices.
The mathematical comparison, totality and uniqueness fields are supplied by
Terms.ofReady and the previously proved pure-ZF constructor rules. -/

namespace LTF.EXPORT.Shared.Fixed
open LTF.C.Hilbert LTF.C.Hilbert.Formula
open Laver.Arith (Term BForm)
open Contexts

/- Shared arithmetic syntax keeps the certificate checks small. The final
matrixSame theorem identifies this DAG with the original matrix exactly. -/
private def t000 : Term 3 := .var ⟨2,by decide⟩
private def t001 : Term 3 := .var ⟨1,by decide⟩
private def t002 : Term 3 := .var ⟨0,by decide⟩
private def t003 : Term 3 := .num 2
private def t004 : Term 3 := .pow t003 t001
private def t005 : Term 3 := .pow t003 t000
private def t006 : Term 4 := .num 0
private def t007 : Term 4 := .var ⟨0,by decide⟩
private def t008 : Term 4 := .num 2
private def t009 : Term 4 := .var ⟨2,by decide⟩
private def t010 : Term 4 := .pow t008 t009
private def t011 : Term 4 := .var ⟨1,by decide⟩
private def t012 : Term 4 := .num 1
private def t013 : Term 4 := .add t010 t012
private def t017 : Term 4 := .add t011 t012
private def t018 : Term 5 := .num 2
private def t019 : Term 5 := .var ⟨3,by decide⟩
private def t020 : Term 5 := .pow t018 t019
private def t021 : Term 5 := .num 1
private def t022 : Term 5 := .add t020 t021
private def t023 : Term 5 := .var ⟨1,by decide⟩
private def t024 : Term 5 := .mul t020 t021
private def t025 : Term 5 := .add t023 t024
private def t026 : Term 5 := .pow t022 t025
private def t027 : Term 6 := .var ⟨3,by decide⟩
private def t028 : Term 6 := .var ⟨0,by decide⟩
private def t029 : Term 6 := .num 2
private def t030 : Term 6 := .var ⟨4,by decide⟩
private def t031 : Term 6 := .pow t029 t030
private def t032 : Term 6 := .num 1
private def t033 : Term 6 := .add t031 t032
private def t034 : Term 6 := .var ⟨2,by decide⟩
private def t035 : Term 6 := .mul t031 t032
private def t036 : Term 6 := .add t034 t035
private def t037 : Term 6 := .pow t033 t036
private def t038 : Term 6 := .num 0
private def t039 : Term 6 := .var ⟨1,by decide⟩
private def t040 : Term 6 := .mul t033 t039
private def t041 : Term 6 := .add t038 t040
private def t042 : Term 6 := .mul t037 t041
private def t043 : Term 6 := .add t028 t042
private def t044 : Term 3 := .num 0
private def t045 : Term 3 := .num 1
private def t046 : Term 3 := .add t004 t045
private def t047 : Term 3 := .mul t004 t004
private def t048 : Term 3 := .pow t046 t047
private def t049 : Term 6 := .mul t031 t034
private def t052 : Term 6 := .add t027 t032
private def t053 : Term 7 := .num 2
private def t054 : Term 7 := .var ⟨5,by decide⟩
private def t055 : Term 7 := .pow t053 t054
private def t056 : Term 7 := .num 1
private def t057 : Term 7 := .add t055 t056
private def t058 : Term 7 := .var ⟨2,by decide⟩
private def t059 : Term 7 := .var ⟨3,by decide⟩
private def t060 : Term 7 := .mul t055 t059
private def t061 : Term 7 := .add t058 t060
private def t062 : Term 7 := .pow t057 t061
private def t063 : Term 8 := .var ⟨5,by decide⟩
private def t064 : Term 8 := .var ⟨0,by decide⟩
private def t065 : Term 8 := .num 2
private def t066 : Term 8 := .var ⟨6,by decide⟩
private def t067 : Term 8 := .pow t065 t066
private def t068 : Term 8 := .num 1
private def t069 : Term 8 := .add t067 t068
private def t070 : Term 8 := .var ⟨3,by decide⟩
private def t071 : Term 8 := .var ⟨4,by decide⟩
private def t072 : Term 8 := .mul t067 t071
private def t073 : Term 8 := .add t070 t072
private def t074 : Term 8 := .pow t069 t073
private def t075 : Term 8 := .var ⟨2,by decide⟩
private def t076 : Term 8 := .var ⟨1,by decide⟩
private def t077 : Term 8 := .mul t069 t076
private def t078 : Term 8 := .add t075 t077
private def t079 : Term 8 := .mul t074 t078
private def t080 : Term 8 := .add t064 t079
private def t081 : Term 4 := .add t007 t012
private def t085 : Term 5 := .mul t020 t023
private def t086 : Term 5 := .add t021 t085
private def t087 : Term 5 := .pow t022 t086
private def t088 : Term 6 := .add t032 t049
private def t089 : Term 6 := .pow t033 t088
private def t090 : Term 6 := .add t034 t032
private def t091 : Term 6 := .add t090 t040
private def t092 : Term 6 := .mul t089 t091
private def t093 : Term 6 := .add t028 t092
private def t094 : Term 6 := .mul t089 t041
private def t095 : Term 6 := .add t028 t094
private def t096 : Term 10 := .num 2
private def t097 : Term 10 := .var ⟨8,by decide⟩
private def t098 : Term 10 := .pow t096 t097
private def t099 : Term 10 := .var ⟨7,by decide⟩
private def t103 : Term 10 := .var ⟨3,by decide⟩
private def t104 : Term 10 := .var ⟨2,by decide⟩
private def t105 : Term 10 := .var ⟨1,by decide⟩
private def t106 : Term 10 := .var ⟨0,by decide⟩
private def t107 : Term 10 := .num 1
private def t108 : Term 10 := .add t098 t107
private def t112 : Term 10 := .add t099 t107
private def t113 : Term 11 := .num 2
private def t114 : Term 11 := .var ⟨9,by decide⟩
private def t115 : Term 11 := .pow t113 t114
private def t116 : Term 11 := .num 1
private def t117 : Term 11 := .add t115 t116
private def t118 : Term 11 := .var ⟨5,by decide⟩
private def t119 : Term 11 := .var ⟨6,by decide⟩
private def t120 : Term 11 := .mul t115 t119
private def t121 : Term 11 := .add t118 t120
private def t122 : Term 11 := .pow t117 t121
private def t123 : Term 12 := .var ⟨9,by decide⟩
private def t124 : Term 12 := .var ⟨0,by decide⟩
private def t125 : Term 12 := .num 2
private def t126 : Term 12 := .var ⟨10,by decide⟩
private def t127 : Term 12 := .pow t125 t126
private def t128 : Term 12 := .num 1
private def t129 : Term 12 := .add t127 t128
private def t130 : Term 12 := .var ⟨6,by decide⟩
private def t131 : Term 12 := .var ⟨7,by decide⟩
private def t132 : Term 12 := .mul t127 t131
private def t133 : Term 12 := .add t130 t132
private def t134 : Term 12 := .pow t129 t133
private def t135 : Term 12 := .var ⟨5,by decide⟩
private def t136 : Term 12 := .var ⟨1,by decide⟩
private def t137 : Term 12 := .mul t129 t136
private def t138 : Term 12 := .add t135 t137
private def t139 : Term 12 := .mul t134 t138
private def t140 : Term 12 := .add t124 t139
private def t144 : Term 11 := .var ⟨7,by decide⟩
private def t145 : Term 11 := .mul t115 t144
private def t146 : Term 11 := .add t119 t145
private def t147 : Term 11 := .pow t117 t146
private def t148 : Term 12 := .var ⟨8,by decide⟩
private def t149 : Term 12 := .mul t127 t148
private def t150 : Term 12 := .add t131 t149
private def t151 : Term 12 := .pow t129 t150
private def t152 : Term 12 := .var ⟨4,by decide⟩
private def t153 : Term 12 := .add t152 t137
private def t154 : Term 12 := .mul t151 t153
private def t155 : Term 12 := .add t124 t154
private def t158 : Term 11 := .add t118 t145
private def t159 : Term 11 := .pow t117 t158
private def t160 : Term 12 := .add t130 t149
private def t161 : Term 12 := .pow t129 t160
private def t162 : Term 12 := .var ⟨3,by decide⟩
private def t163 : Term 12 := .add t162 t137
private def t164 : Term 12 := .mul t161 t163
private def t165 : Term 12 := .add t124 t164
private def t168 : Term 11 := .var ⟨4,by decide⟩
private def t169 : Term 11 := .add t168 t145
private def t170 : Term 11 := .pow t117 t169
private def t171 : Term 12 := .add t135 t149
private def t172 : Term 12 := .pow t129 t171
private def t173 : Term 12 := .var ⟨2,by decide⟩
private def t174 : Term 12 := .add t173 t137
private def t175 : Term 12 := .mul t172 t174
private def t176 : Term 12 := .add t124 t175
private def t180 : Term 11 := .var ⟨2,by decide⟩
private def t181 : Term 11 := .var ⟨3,by decide⟩
private def t182 : Term 11 := .mul t115 t181
private def t183 : Term 11 := .add t180 t182
private def t184 : Term 11 := .pow t117 t183
private def t185 : Term 12 := .mul t127 t152
private def t186 : Term 12 := .add t162 t185
private def t187 : Term 12 := .pow t129 t186
private def t188 : Term 12 := .mul t187 t174
private def t189 : Term 12 := .add t124 t188
private def t190 : Term 9 := .num 2
private def t191 : Term 9 := .var ⟨7,by decide⟩
private def t192 : Term 9 := .pow t190 t191

private def p000 : BForm 4 := .lt t006 t007
private def p001 : BForm 4 := .lt t006 t013
private def p002 : BForm 6 := .eq t027 t043
private def p003 : BForm 5 := .ex t026 p002
private def p004 : BForm 4 := .ex t017 p003
private def p005 : BForm 4 := .and p001 p004
private def p006 : BForm 4 := .neg p005
private def p007 : BForm 4 := .imp p000 p006
private def p008 : BForm 3 := .all t005 p007
private def p009 : BForm 3 := .lt t044 t001
private def p010 : BForm 3 := .lt t002 t048
private def p011 : BForm 6 := .lt t028 t033
private def p012 : BForm 8 := .eq t063 t080
private def p013 : BForm 7 := .ex t062 p012
private def p014 : BForm 6 := .ex t052 p013
private def p015 : BForm 6 := .and p011 p014
private def p016 : BForm 5 := .ex t020 p015
private def p017 : BForm 4 := .all t010 p016
private def p018 : BForm 3 := .all t004 p017
private def p019 : BForm 4 := .lt t081 t010
private def p020 : BForm 4 := .lt t081 t013
private def p021 : BForm 6 := .eq t027 t093
private def p022 : BForm 5 := .ex t087 p021
private def p023 : BForm 4 := .ex t017 p022
private def p024 : BForm 4 := .and p020 p023
private def p025 : BForm 4 := .imp p019 p024
private def p026 : BForm 4 := .eq t081 t010
private def p027 : BForm 6 := .eq t027 t095
private def p028 : BForm 5 := .ex t087 p027
private def p029 : BForm 4 := .ex t017 p028
private def p030 : BForm 4 := .and p001 p029
private def p031 : BForm 4 := .imp p026 p030
private def p032 : BForm 4 := .and p025 p031
private def p033 : BForm 3 := .all t004 p032
private def p034 : BForm 10 := .lt t103 t108
private def p035 : BForm 12 := .eq t123 t140
private def p036 : BForm 11 := .ex t122 p035
private def p037 : BForm 10 := .ex t112 p036
private def p038 : BForm 10 := .and p034 p037
private def p039 : BForm 10 := .lt t104 t108
private def p040 : BForm 12 := .eq t123 t155
private def p041 : BForm 11 := .ex t147 p040
private def p042 : BForm 10 := .ex t112 p041
private def p043 : BForm 10 := .and p039 p042
private def p044 : BForm 10 := .lt t105 t108
private def p045 : BForm 12 := .eq t123 t165
private def p046 : BForm 11 := .ex t159 p045
private def p047 : BForm 10 := .ex t112 p046
private def p048 : BForm 10 := .and p044 p047
private def p049 : BForm 10 := .lt t106 t108
private def p050 : BForm 12 := .eq t123 t176
private def p051 : BForm 11 := .ex t170 p050
private def p052 : BForm 10 := .ex t112 p051
private def p053 : BForm 10 := .and p049 p052
private def p054 : BForm 12 := .eq t123 t189
private def p055 : BForm 11 := .ex t184 p054
private def p056 : BForm 10 := .ex t112 p055
private def p057 : BForm 10 := .and p049 p056
private def p058 : BForm 10 := .and p053 p057
private def p059 : BForm 10 := .and p048 p058
private def p060 : BForm 10 := .and p043 p059
private def p061 : BForm 10 := .and p038 p060
private def p062 : BForm 9 := .ex t192 p061
private def p063 : BForm 8 := .ex t067 p062
private def p064 : BForm 7 := .ex t055 p063
private def p065 : BForm 6 := .ex t031 p064
private def p066 : BForm 5 := .all t020 p065
private def p067 : BForm 4 := .all t010 p066
private def p068 : BForm 3 := .all t004 p067
private def p069 : BForm 3 := .and p033 p068
private def p070 : BForm 3 := .and p018 p069
private def p071 : BForm 3 := .lt t004 t005
private def p072 : BForm 3 := .neg p071
private def p073 : BForm 3 := .and p072 p008
private def p074 : BForm 3 := .and p070 p073
private def p075 : BForm 3 := .and p010 p074
private def p076 : BForm 3 := .and p009 p075

private theorem matrixSame : p076 = Laver.Arith.matrix := rfl

/- A compound readiness certificate reuses its two child certificates;
only its own local syntactic check is evaluated again. -/
private theorem addReady {n r d z w : Nat} {t u : Term n}
    (left : Terms.ready r d t (z+1) (w+1) = true)
    (right : Terms.ready r d u (z+2) (w+2) = true)
    (here : Terms.nodeReady .plus r d t u z w = true) :
    Terms.ready r d (.add t u) z w = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨left,right⟩,here⟩

private theorem mulReady {n r d z w : Nat} {t u : Term n}
    (left : Terms.ready r d t (z+1) (w+1) = true)
    (right : Terms.ready r d u (z+2) (w+2) = true)
    (here : Terms.nodeReady .times r d t u z w = true) :
    Terms.ready r d (.mul t u) z w = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨left,right⟩,here⟩

private theorem powReady {n r d z w : Nat} {t u : Term n}
    (left : Terms.ready r d t (z+1) (w+1) = true)
    (right : Terms.ready r d u (z+2) (w+2) = true)
    (here : Terms.nodeReady .power r d t u z w = true) :
    Terms.ready r d (.pow t u) z w = true :=
  Bool.and_eq_true_iff.mpr ⟨Bool.and_eq_true_iff.mpr ⟨left,right⟩,here⟩

private theorem ready000 : Terms.ready parameter 3 t006 3 8192 = true := by
  decide +kernel

private theorem ready001 : Terms.ready parameter 3 t007 4 8192 = true := by
  decide +kernel

private theorem ready002 : Terms.ready parameter 3 t008 6 8194 = true := by
  decide +kernel

private theorem ready003 : Terms.ready parameter 3 t009 7 8195 = true := by
  decide +kernel

private theorem node004 :
    Terms.nodeReady .power parameter 3 t008 t009 5 8193 = true := by
  decide +kernel
private theorem ready004 : Terms.ready parameter 3 t010 5 8193 = true :=
  powReady ready002 ready003 node004

private theorem ready005 : Terms.ready parameter 3 t012 6 8194 = true := by
  decide +kernel

private theorem node006 :
    Terms.nodeReady .plus parameter 3 t010 t012 4 8192 = true := by
  decide +kernel
private theorem ready006 : Terms.ready parameter 3 t013 4 8192 = true :=
  addReady ready004 ready005 node006

private theorem ready007 : Terms.ready parameter 5 t027 5 8192 = true := by
  decide +kernel

private theorem ready008 : Terms.ready parameter 5 t028 7 8193 = true := by
  decide +kernel

private theorem ready009 : Terms.ready parameter 5 t029 12 8198 = true := by
  decide +kernel

private theorem ready010 : Terms.ready parameter 5 t030 13 8199 = true := by
  decide +kernel

private theorem node011 :
    Terms.nodeReady .power parameter 5 t029 t030 11 8197 = true := by
  decide +kernel
private theorem ready011 : Terms.ready parameter 5 t031 11 8197 = true :=
  powReady ready009 ready010 node011

private theorem ready012 : Terms.ready parameter 5 t032 12 8198 = true := by
  decide +kernel

private theorem node013 :
    Terms.nodeReady .plus parameter 5 t031 t032 10 8196 = true := by
  decide +kernel
private theorem ready013 : Terms.ready parameter 5 t033 10 8196 = true :=
  addReady ready011 ready012 node013

private theorem ready014 : Terms.ready parameter 5 t034 12 8198 = true := by
  decide +kernel

private theorem ready015 : Terms.ready parameter 5 t029 15 8201 = true := by
  decide +kernel

private theorem ready016 : Terms.ready parameter 5 t030 16 8202 = true := by
  decide +kernel

private theorem node017 :
    Terms.nodeReady .power parameter 5 t029 t030 14 8200 = true := by
  decide +kernel
private theorem ready017 : Terms.ready parameter 5 t031 14 8200 = true :=
  powReady ready015 ready016 node017

private theorem ready018 : Terms.ready parameter 5 t032 15 8201 = true := by
  decide +kernel

private theorem node019 :
    Terms.nodeReady .times parameter 5 t031 t032 13 8199 = true := by
  decide +kernel
private theorem ready019 : Terms.ready parameter 5 t035 13 8199 = true :=
  mulReady ready017 ready018 node019

private theorem node020 :
    Terms.nodeReady .plus parameter 5 t034 t035 11 8197 = true := by
  decide +kernel
private theorem ready020 : Terms.ready parameter 5 t036 11 8197 = true :=
  addReady ready014 ready019 node020

private theorem node021 :
    Terms.nodeReady .power parameter 5 t033 t036 9 8195 = true := by
  decide +kernel
private theorem ready021 : Terms.ready parameter 5 t037 9 8195 = true :=
  powReady ready013 ready020 node021

private theorem ready022 : Terms.ready parameter 5 t038 11 8197 = true := by
  decide +kernel

private theorem node023 :
    Terms.nodeReady .plus parameter 5 t031 t032 13 8199 = true := by
  decide +kernel
private theorem ready023 : Terms.ready parameter 5 t033 13 8199 = true :=
  addReady ready017 ready018 node023

private theorem ready024 : Terms.ready parameter 5 t039 14 8200 = true := by
  decide +kernel

private theorem node025 :
    Terms.nodeReady .times parameter 5 t033 t039 12 8198 = true := by
  decide +kernel
private theorem ready025 : Terms.ready parameter 5 t040 12 8198 = true :=
  mulReady ready023 ready024 node025

private theorem node026 :
    Terms.nodeReady .plus parameter 5 t038 t040 10 8196 = true := by
  decide +kernel
private theorem ready026 : Terms.ready parameter 5 t041 10 8196 = true :=
  addReady ready022 ready025 node026

private theorem node027 :
    Terms.nodeReady .times parameter 5 t037 t041 8 8194 = true := by
  decide +kernel
private theorem ready027 : Terms.ready parameter 5 t042 8 8194 = true :=
  mulReady ready021 ready026 node027

private theorem node028 :
    Terms.nodeReady .plus parameter 5 t028 t042 6 8192 = true := by
  decide +kernel
private theorem ready028 : Terms.ready parameter 5 t043 6 8192 = true :=
  addReady ready008 ready027 node028

private theorem ready029 : Terms.ready parameter 4 t018 8 8195 = true := by
  decide +kernel

private theorem ready030 : Terms.ready parameter 4 t019 9 8196 = true := by
  decide +kernel

private theorem node031 :
    Terms.nodeReady .power parameter 4 t018 t019 7 8194 = true := by
  decide +kernel
private theorem ready031 : Terms.ready parameter 4 t020 7 8194 = true :=
  powReady ready029 ready030 node031

private theorem ready032 : Terms.ready parameter 4 t021 8 8195 = true := by
  decide +kernel

private theorem node033 :
    Terms.nodeReady .plus parameter 4 t020 t021 6 8193 = true := by
  decide +kernel
private theorem ready033 : Terms.ready parameter 4 t022 6 8193 = true :=
  addReady ready031 ready032 node033

private theorem ready034 : Terms.ready parameter 4 t023 8 8195 = true := by
  decide +kernel

private theorem ready035 : Terms.ready parameter 4 t018 11 8198 = true := by
  decide +kernel

private theorem ready036 : Terms.ready parameter 4 t019 12 8199 = true := by
  decide +kernel

private theorem node037 :
    Terms.nodeReady .power parameter 4 t018 t019 10 8197 = true := by
  decide +kernel
private theorem ready037 : Terms.ready parameter 4 t020 10 8197 = true :=
  powReady ready035 ready036 node037

private theorem ready038 : Terms.ready parameter 4 t021 11 8198 = true := by
  decide +kernel

private theorem node039 :
    Terms.nodeReady .times parameter 4 t020 t021 9 8196 = true := by
  decide +kernel
private theorem ready039 : Terms.ready parameter 4 t024 9 8196 = true :=
  mulReady ready037 ready038 node039

private theorem node040 :
    Terms.nodeReady .plus parameter 4 t023 t024 7 8194 = true := by
  decide +kernel
private theorem ready040 : Terms.ready parameter 4 t025 7 8194 = true :=
  addReady ready034 ready039 node040

private theorem node041 :
    Terms.nodeReady .power parameter 4 t022 t025 5 8192 = true := by
  decide +kernel
private theorem ready041 : Terms.ready parameter 4 t026 5 8192 = true :=
  powReady ready033 ready040 node041

private theorem ready042 : Terms.ready parameter 3 t011 5 8193 = true := by
  decide +kernel

private theorem node043 :
    Terms.nodeReady .plus parameter 3 t011 t012 4 8192 = true := by
  decide +kernel
private theorem ready043 : Terms.ready parameter 3 t017 4 8192 = true :=
  addReady ready042 ready005 node043

private theorem ready044 : Terms.ready parameter 2 t003 4 8193 = true := by
  decide +kernel

private theorem ready045 : Terms.ready parameter 2 t000 5 8194 = true := by
  decide +kernel

private theorem node046 :
    Terms.nodeReady .power parameter 2 t003 t000 3 8192 = true := by
  decide +kernel
private theorem ready046 : Terms.ready parameter 2 t005 3 8192 = true :=
  powReady ready044 ready045 node046

private theorem ready047 : Terms.ready parameter 2 t044 2 8192 = true := by
  decide +kernel

private theorem ready048 : Terms.ready parameter 2 t001 3 8192 = true := by
  decide +kernel

private theorem ready049 : Terms.ready parameter 2 t002 2 8192 = true := by
  decide +kernel

private theorem ready050 : Terms.ready parameter 2 t003 6 8195 = true := by
  decide +kernel

private theorem ready051 : Terms.ready parameter 2 t001 7 8196 = true := by
  decide +kernel

private theorem node052 :
    Terms.nodeReady .power parameter 2 t003 t001 5 8194 = true := by
  decide +kernel
private theorem ready052 : Terms.ready parameter 2 t004 5 8194 = true :=
  powReady ready050 ready051 node052

private theorem ready053 : Terms.ready parameter 2 t045 6 8195 = true := by
  decide +kernel

private theorem node054 :
    Terms.nodeReady .plus parameter 2 t004 t045 4 8193 = true := by
  decide +kernel
private theorem ready054 : Terms.ready parameter 2 t046 4 8193 = true :=
  addReady ready052 ready053 node054

private theorem ready055 : Terms.ready parameter 2 t003 7 8196 = true := by
  decide +kernel

private theorem ready056 : Terms.ready parameter 2 t001 8 8197 = true := by
  decide +kernel

private theorem node057 :
    Terms.nodeReady .power parameter 2 t003 t001 6 8195 = true := by
  decide +kernel
private theorem ready057 : Terms.ready parameter 2 t004 6 8195 = true :=
  powReady ready055 ready056 node057

private theorem ready058 : Terms.ready parameter 2 t003 8 8197 = true := by
  decide +kernel

private theorem ready059 : Terms.ready parameter 2 t001 9 8198 = true := by
  decide +kernel

private theorem node060 :
    Terms.nodeReady .power parameter 2 t003 t001 7 8196 = true := by
  decide +kernel
private theorem ready060 : Terms.ready parameter 2 t004 7 8196 = true :=
  powReady ready058 ready059 node060

private theorem node061 :
    Terms.nodeReady .times parameter 2 t004 t004 5 8194 = true := by
  decide +kernel
private theorem ready061 : Terms.ready parameter 2 t047 5 8194 = true :=
  mulReady ready057 ready060 node061

private theorem node062 :
    Terms.nodeReady .power parameter 2 t046 t047 3 8192 = true := by
  decide +kernel
private theorem ready062 : Terms.ready parameter 2 t048 3 8192 = true :=
  powReady ready054 ready061 node062

private theorem ready063 : Terms.ready parameter 5 t028 5 8192 = true := by
  decide +kernel

private theorem ready064 : Terms.ready parameter 5 t029 8 8194 = true := by
  decide +kernel

private theorem ready065 : Terms.ready parameter 5 t030 9 8195 = true := by
  decide +kernel

private theorem node066 :
    Terms.nodeReady .power parameter 5 t029 t030 7 8193 = true := by
  decide +kernel
private theorem ready066 : Terms.ready parameter 5 t031 7 8193 = true :=
  powReady ready064 ready065 node066

private theorem ready067 : Terms.ready parameter 5 t032 8 8194 = true := by
  decide +kernel

private theorem node068 :
    Terms.nodeReady .plus parameter 5 t031 t032 6 8192 = true := by
  decide +kernel
private theorem ready068 : Terms.ready parameter 5 t033 6 8192 = true :=
  addReady ready066 ready067 node068

private theorem ready069 : Terms.ready parameter 7 t063 7 8192 = true := by
  decide +kernel

private theorem ready070 : Terms.ready parameter 7 t064 9 8193 = true := by
  decide +kernel

private theorem ready071 : Terms.ready parameter 7 t065 14 8198 = true := by
  decide +kernel

private theorem ready072 : Terms.ready parameter 7 t066 15 8199 = true := by
  decide +kernel

private theorem node073 :
    Terms.nodeReady .power parameter 7 t065 t066 13 8197 = true := by
  decide +kernel
private theorem ready073 : Terms.ready parameter 7 t067 13 8197 = true :=
  powReady ready071 ready072 node073

private theorem ready074 : Terms.ready parameter 7 t068 14 8198 = true := by
  decide +kernel

private theorem node075 :
    Terms.nodeReady .plus parameter 7 t067 t068 12 8196 = true := by
  decide +kernel
private theorem ready075 : Terms.ready parameter 7 t069 12 8196 = true :=
  addReady ready073 ready074 node075

private theorem ready076 : Terms.ready parameter 7 t070 14 8198 = true := by
  decide +kernel

private theorem ready077 : Terms.ready parameter 7 t065 17 8201 = true := by
  decide +kernel

private theorem ready078 : Terms.ready parameter 7 t066 18 8202 = true := by
  decide +kernel

private theorem node079 :
    Terms.nodeReady .power parameter 7 t065 t066 16 8200 = true := by
  decide +kernel
private theorem ready079 : Terms.ready parameter 7 t067 16 8200 = true :=
  powReady ready077 ready078 node079

private theorem ready080 : Terms.ready parameter 7 t071 17 8201 = true := by
  decide +kernel

private theorem node081 :
    Terms.nodeReady .times parameter 7 t067 t071 15 8199 = true := by
  decide +kernel
private theorem ready081 : Terms.ready parameter 7 t072 15 8199 = true :=
  mulReady ready079 ready080 node081

private theorem node082 :
    Terms.nodeReady .plus parameter 7 t070 t072 13 8197 = true := by
  decide +kernel
private theorem ready082 : Terms.ready parameter 7 t073 13 8197 = true :=
  addReady ready076 ready081 node082

private theorem node083 :
    Terms.nodeReady .power parameter 7 t069 t073 11 8195 = true := by
  decide +kernel
private theorem ready083 : Terms.ready parameter 7 t074 11 8195 = true :=
  powReady ready075 ready082 node083

private theorem ready084 : Terms.ready parameter 7 t075 13 8197 = true := by
  decide +kernel

private theorem ready085 : Terms.ready parameter 7 t068 17 8201 = true := by
  decide +kernel

private theorem node086 :
    Terms.nodeReady .plus parameter 7 t067 t068 15 8199 = true := by
  decide +kernel
private theorem ready086 : Terms.ready parameter 7 t069 15 8199 = true :=
  addReady ready079 ready085 node086

private theorem ready087 : Terms.ready parameter 7 t076 16 8200 = true := by
  decide +kernel

private theorem node088 :
    Terms.nodeReady .times parameter 7 t069 t076 14 8198 = true := by
  decide +kernel
private theorem ready088 : Terms.ready parameter 7 t077 14 8198 = true :=
  mulReady ready086 ready087 node088

private theorem node089 :
    Terms.nodeReady .plus parameter 7 t075 t077 12 8196 = true := by
  decide +kernel
private theorem ready089 : Terms.ready parameter 7 t078 12 8196 = true :=
  addReady ready084 ready088 node089

private theorem node090 :
    Terms.nodeReady .times parameter 7 t074 t078 10 8194 = true := by
  decide +kernel
private theorem ready090 : Terms.ready parameter 7 t079 10 8194 = true :=
  mulReady ready083 ready089 node090

private theorem node091 :
    Terms.nodeReady .plus parameter 7 t064 t079 8 8192 = true := by
  decide +kernel
private theorem ready091 : Terms.ready parameter 7 t080 8 8192 = true :=
  addReady ready070 ready090 node091

private theorem ready092 : Terms.ready parameter 6 t053 10 8195 = true := by
  decide +kernel

private theorem ready093 : Terms.ready parameter 6 t054 11 8196 = true := by
  decide +kernel

private theorem node094 :
    Terms.nodeReady .power parameter 6 t053 t054 9 8194 = true := by
  decide +kernel
private theorem ready094 : Terms.ready parameter 6 t055 9 8194 = true :=
  powReady ready092 ready093 node094

private theorem ready095 : Terms.ready parameter 6 t056 10 8195 = true := by
  decide +kernel

private theorem node096 :
    Terms.nodeReady .plus parameter 6 t055 t056 8 8193 = true := by
  decide +kernel
private theorem ready096 : Terms.ready parameter 6 t057 8 8193 = true :=
  addReady ready094 ready095 node096

private theorem ready097 : Terms.ready parameter 6 t058 10 8195 = true := by
  decide +kernel

private theorem ready098 : Terms.ready parameter 6 t053 13 8198 = true := by
  decide +kernel

private theorem ready099 : Terms.ready parameter 6 t054 14 8199 = true := by
  decide +kernel

private theorem node100 :
    Terms.nodeReady .power parameter 6 t053 t054 12 8197 = true := by
  decide +kernel
private theorem ready100 : Terms.ready parameter 6 t055 12 8197 = true :=
  powReady ready098 ready099 node100

private theorem ready101 : Terms.ready parameter 6 t059 13 8198 = true := by
  decide +kernel

private theorem node102 :
    Terms.nodeReady .times parameter 6 t055 t059 11 8196 = true := by
  decide +kernel
private theorem ready102 : Terms.ready parameter 6 t060 11 8196 = true :=
  mulReady ready100 ready101 node102

private theorem node103 :
    Terms.nodeReady .plus parameter 6 t058 t060 9 8194 = true := by
  decide +kernel
private theorem ready103 : Terms.ready parameter 6 t061 9 8194 = true :=
  addReady ready097 ready102 node103

private theorem node104 :
    Terms.nodeReady .power parameter 6 t057 t061 7 8192 = true := by
  decide +kernel
private theorem ready104 : Terms.ready parameter 6 t062 7 8192 = true :=
  powReady ready096 ready103 node104

private theorem ready105 : Terms.ready parameter 5 t027 7 8193 = true := by
  decide +kernel

private theorem node106 :
    Terms.nodeReady .plus parameter 5 t027 t032 6 8192 = true := by
  decide +kernel
private theorem ready106 : Terms.ready parameter 5 t052 6 8192 = true :=
  addReady ready105 ready067 node106

private theorem ready107 : Terms.ready parameter 4 t018 6 8193 = true := by
  decide +kernel

private theorem ready108 : Terms.ready parameter 4 t019 7 8194 = true := by
  decide +kernel

private theorem node109 :
    Terms.nodeReady .power parameter 4 t018 t019 5 8192 = true := by
  decide +kernel
private theorem ready109 : Terms.ready parameter 4 t020 5 8192 = true :=
  powReady ready107 ready108 node109

private theorem ready110 : Terms.ready parameter 3 t008 5 8193 = true := by
  decide +kernel

private theorem ready111 : Terms.ready parameter 3 t009 6 8194 = true := by
  decide +kernel

private theorem node112 :
    Terms.nodeReady .power parameter 3 t008 t009 4 8192 = true := by
  decide +kernel
private theorem ready112 : Terms.ready parameter 3 t010 4 8192 = true :=
  powReady ready110 ready111 node112

private theorem ready113 : Terms.ready parameter 2 t001 5 8194 = true := by
  decide +kernel

private theorem node114 :
    Terms.nodeReady .power parameter 2 t003 t001 3 8192 = true := by
  decide +kernel
private theorem ready114 : Terms.ready parameter 2 t004 3 8192 = true :=
  powReady ready044 ready113 node114

private theorem ready115 : Terms.ready parameter 3 t007 4 8193 = true := by
  decide +kernel

private theorem ready116 : Terms.ready parameter 3 t012 5 8194 = true := by
  decide +kernel

private theorem node117 :
    Terms.nodeReady .plus parameter 3 t007 t012 3 8192 = true := by
  decide +kernel
private theorem ready117 : Terms.ready parameter 3 t081 3 8192 = true :=
  addReady ready115 ready116 node117

private theorem ready118 : Terms.ready parameter 5 t034 15 8201 = true := by
  decide +kernel

private theorem node119 :
    Terms.nodeReady .times parameter 5 t031 t034 13 8199 = true := by
  decide +kernel
private theorem ready119 : Terms.ready parameter 5 t049 13 8199 = true :=
  mulReady ready017 ready118 node119

private theorem node120 :
    Terms.nodeReady .plus parameter 5 t032 t049 11 8197 = true := by
  decide +kernel
private theorem ready120 : Terms.ready parameter 5 t088 11 8197 = true :=
  addReady ready012 ready119 node120

private theorem node121 :
    Terms.nodeReady .power parameter 5 t033 t088 9 8195 = true := by
  decide +kernel
private theorem ready121 : Terms.ready parameter 5 t089 9 8195 = true :=
  powReady ready013 ready120 node121

private theorem ready122 : Terms.ready parameter 5 t032 13 8199 = true := by
  decide +kernel

private theorem node123 :
    Terms.nodeReady .plus parameter 5 t034 t032 11 8197 = true := by
  decide +kernel
private theorem ready123 : Terms.ready parameter 5 t090 11 8197 = true :=
  addReady ready014 ready122 node123

private theorem node124 :
    Terms.nodeReady .plus parameter 5 t090 t040 10 8196 = true := by
  decide +kernel
private theorem ready124 : Terms.ready parameter 5 t091 10 8196 = true :=
  addReady ready123 ready025 node124

private theorem node125 :
    Terms.nodeReady .times parameter 5 t089 t091 8 8194 = true := by
  decide +kernel
private theorem ready125 : Terms.ready parameter 5 t092 8 8194 = true :=
  mulReady ready121 ready124 node125

private theorem node126 :
    Terms.nodeReady .plus parameter 5 t028 t092 6 8192 = true := by
  decide +kernel
private theorem ready126 : Terms.ready parameter 5 t093 6 8192 = true :=
  addReady ready008 ready125 node126

private theorem ready127 : Terms.ready parameter 4 t023 11 8198 = true := by
  decide +kernel

private theorem node128 :
    Terms.nodeReady .times parameter 4 t020 t023 9 8196 = true := by
  decide +kernel
private theorem ready128 : Terms.ready parameter 4 t085 9 8196 = true :=
  mulReady ready037 ready127 node128

private theorem node129 :
    Terms.nodeReady .plus parameter 4 t021 t085 7 8194 = true := by
  decide +kernel
private theorem ready129 : Terms.ready parameter 4 t086 7 8194 = true :=
  addReady ready032 ready128 node129

private theorem node130 :
    Terms.nodeReady .power parameter 4 t022 t086 5 8192 = true := by
  decide +kernel
private theorem ready130 : Terms.ready parameter 4 t087 5 8192 = true :=
  powReady ready033 ready129 node130

private theorem node131 :
    Terms.nodeReady .times parameter 5 t089 t041 8 8194 = true := by
  decide +kernel
private theorem ready131 : Terms.ready parameter 5 t094 8 8194 = true :=
  mulReady ready121 ready026 node131

private theorem node132 :
    Terms.nodeReady .plus parameter 5 t028 t094 6 8192 = true := by
  decide +kernel
private theorem ready132 : Terms.ready parameter 5 t095 6 8192 = true :=
  addReady ready008 ready131 node132

private theorem ready133 : Terms.ready parameter 9 t103 9 8192 = true := by
  decide +kernel

private theorem ready134 : Terms.ready parameter 9 t096 12 8194 = true := by
  decide +kernel

private theorem ready135 : Terms.ready parameter 9 t097 13 8195 = true := by
  decide +kernel

private theorem node136 :
    Terms.nodeReady .power parameter 9 t096 t097 11 8193 = true := by
  decide +kernel
private theorem ready136 : Terms.ready parameter 9 t098 11 8193 = true :=
  powReady ready134 ready135 node136

private theorem ready137 : Terms.ready parameter 9 t107 12 8194 = true := by
  decide +kernel

private theorem node138 :
    Terms.nodeReady .plus parameter 9 t098 t107 10 8192 = true := by
  decide +kernel
private theorem ready138 : Terms.ready parameter 9 t108 10 8192 = true :=
  addReady ready136 ready137 node138

private theorem ready139 : Terms.ready parameter 11 t123 11 8192 = true := by
  decide +kernel

private theorem ready140 : Terms.ready parameter 11 t124 13 8193 = true := by
  decide +kernel

private theorem ready141 : Terms.ready parameter 11 t125 18 8198 = true := by
  decide +kernel

private theorem ready142 : Terms.ready parameter 11 t126 19 8199 = true := by
  decide +kernel

private theorem node143 :
    Terms.nodeReady .power parameter 11 t125 t126 17 8197 = true := by
  decide +kernel
private theorem ready143 : Terms.ready parameter 11 t127 17 8197 = true :=
  powReady ready141 ready142 node143

private theorem ready144 : Terms.ready parameter 11 t128 18 8198 = true := by
  decide +kernel

private theorem node145 :
    Terms.nodeReady .plus parameter 11 t127 t128 16 8196 = true := by
  decide +kernel
private theorem ready145 : Terms.ready parameter 11 t129 16 8196 = true :=
  addReady ready143 ready144 node145

private theorem ready146 : Terms.ready parameter 11 t130 18 8198 = true := by
  decide +kernel

private theorem ready147 : Terms.ready parameter 11 t125 21 8201 = true := by
  decide +kernel

private theorem ready148 : Terms.ready parameter 11 t126 22 8202 = true := by
  decide +kernel

private theorem node149 :
    Terms.nodeReady .power parameter 11 t125 t126 20 8200 = true := by
  decide +kernel
private theorem ready149 : Terms.ready parameter 11 t127 20 8200 = true :=
  powReady ready147 ready148 node149

private theorem ready150 : Terms.ready parameter 11 t131 21 8201 = true := by
  decide +kernel

private theorem node151 :
    Terms.nodeReady .times parameter 11 t127 t131 19 8199 = true := by
  decide +kernel
private theorem ready151 : Terms.ready parameter 11 t132 19 8199 = true :=
  mulReady ready149 ready150 node151

private theorem node152 :
    Terms.nodeReady .plus parameter 11 t130 t132 17 8197 = true := by
  decide +kernel
private theorem ready152 : Terms.ready parameter 11 t133 17 8197 = true :=
  addReady ready146 ready151 node152

private theorem node153 :
    Terms.nodeReady .power parameter 11 t129 t133 15 8195 = true := by
  decide +kernel
private theorem ready153 : Terms.ready parameter 11 t134 15 8195 = true :=
  powReady ready145 ready152 node153

private theorem ready154 : Terms.ready parameter 11 t135 17 8197 = true := by
  decide +kernel

private theorem ready155 : Terms.ready parameter 11 t128 21 8201 = true := by
  decide +kernel

private theorem node156 :
    Terms.nodeReady .plus parameter 11 t127 t128 19 8199 = true := by
  decide +kernel
private theorem ready156 : Terms.ready parameter 11 t129 19 8199 = true :=
  addReady ready149 ready155 node156

private theorem ready157 : Terms.ready parameter 11 t136 20 8200 = true := by
  decide +kernel

private theorem node158 :
    Terms.nodeReady .times parameter 11 t129 t136 18 8198 = true := by
  decide +kernel
private theorem ready158 : Terms.ready parameter 11 t137 18 8198 = true :=
  mulReady ready156 ready157 node158

private theorem node159 :
    Terms.nodeReady .plus parameter 11 t135 t137 16 8196 = true := by
  decide +kernel
private theorem ready159 : Terms.ready parameter 11 t138 16 8196 = true :=
  addReady ready154 ready158 node159

private theorem node160 :
    Terms.nodeReady .times parameter 11 t134 t138 14 8194 = true := by
  decide +kernel
private theorem ready160 : Terms.ready parameter 11 t139 14 8194 = true :=
  mulReady ready153 ready159 node160

private theorem node161 :
    Terms.nodeReady .plus parameter 11 t124 t139 12 8192 = true := by
  decide +kernel
private theorem ready161 : Terms.ready parameter 11 t140 12 8192 = true :=
  addReady ready140 ready160 node161

private theorem ready162 : Terms.ready parameter 10 t113 14 8195 = true := by
  decide +kernel

private theorem ready163 : Terms.ready parameter 10 t114 15 8196 = true := by
  decide +kernel

private theorem node164 :
    Terms.nodeReady .power parameter 10 t113 t114 13 8194 = true := by
  decide +kernel
private theorem ready164 : Terms.ready parameter 10 t115 13 8194 = true :=
  powReady ready162 ready163 node164

private theorem ready165 : Terms.ready parameter 10 t116 14 8195 = true := by
  decide +kernel

private theorem node166 :
    Terms.nodeReady .plus parameter 10 t115 t116 12 8193 = true := by
  decide +kernel
private theorem ready166 : Terms.ready parameter 10 t117 12 8193 = true :=
  addReady ready164 ready165 node166

private theorem ready167 : Terms.ready parameter 10 t118 14 8195 = true := by
  decide +kernel

private theorem ready168 : Terms.ready parameter 10 t113 17 8198 = true := by
  decide +kernel

private theorem ready169 : Terms.ready parameter 10 t114 18 8199 = true := by
  decide +kernel

private theorem node170 :
    Terms.nodeReady .power parameter 10 t113 t114 16 8197 = true := by
  decide +kernel
private theorem ready170 : Terms.ready parameter 10 t115 16 8197 = true :=
  powReady ready168 ready169 node170

private theorem ready171 : Terms.ready parameter 10 t119 17 8198 = true := by
  decide +kernel

private theorem node172 :
    Terms.nodeReady .times parameter 10 t115 t119 15 8196 = true := by
  decide +kernel
private theorem ready172 : Terms.ready parameter 10 t120 15 8196 = true :=
  mulReady ready170 ready171 node172

private theorem node173 :
    Terms.nodeReady .plus parameter 10 t118 t120 13 8194 = true := by
  decide +kernel
private theorem ready173 : Terms.ready parameter 10 t121 13 8194 = true :=
  addReady ready167 ready172 node173

private theorem node174 :
    Terms.nodeReady .power parameter 10 t117 t121 11 8192 = true := by
  decide +kernel
private theorem ready174 : Terms.ready parameter 10 t122 11 8192 = true :=
  powReady ready166 ready173 node174

private theorem ready175 : Terms.ready parameter 9 t099 11 8193 = true := by
  decide +kernel

private theorem node176 :
    Terms.nodeReady .plus parameter 9 t099 t107 10 8192 = true := by
  decide +kernel
private theorem ready176 : Terms.ready parameter 9 t112 10 8192 = true :=
  addReady ready175 ready137 node176

private theorem ready177 : Terms.ready parameter 9 t104 9 8192 = true := by
  decide +kernel

private theorem ready178 : Terms.ready parameter 11 t131 18 8198 = true := by
  decide +kernel

private theorem ready179 : Terms.ready parameter 11 t148 21 8201 = true := by
  decide +kernel

private theorem node180 :
    Terms.nodeReady .times parameter 11 t127 t148 19 8199 = true := by
  decide +kernel
private theorem ready180 : Terms.ready parameter 11 t149 19 8199 = true :=
  mulReady ready149 ready179 node180

private theorem node181 :
    Terms.nodeReady .plus parameter 11 t131 t149 17 8197 = true := by
  decide +kernel
private theorem ready181 : Terms.ready parameter 11 t150 17 8197 = true :=
  addReady ready178 ready180 node181

private theorem node182 :
    Terms.nodeReady .power parameter 11 t129 t150 15 8195 = true := by
  decide +kernel
private theorem ready182 : Terms.ready parameter 11 t151 15 8195 = true :=
  powReady ready145 ready181 node182

private theorem ready183 : Terms.ready parameter 11 t152 17 8197 = true := by
  decide +kernel

private theorem node184 :
    Terms.nodeReady .plus parameter 11 t152 t137 16 8196 = true := by
  decide +kernel
private theorem ready184 : Terms.ready parameter 11 t153 16 8196 = true :=
  addReady ready183 ready158 node184

private theorem node185 :
    Terms.nodeReady .times parameter 11 t151 t153 14 8194 = true := by
  decide +kernel
private theorem ready185 : Terms.ready parameter 11 t154 14 8194 = true :=
  mulReady ready182 ready184 node185

private theorem node186 :
    Terms.nodeReady .plus parameter 11 t124 t154 12 8192 = true := by
  decide +kernel
private theorem ready186 : Terms.ready parameter 11 t155 12 8192 = true :=
  addReady ready140 ready185 node186

private theorem ready187 : Terms.ready parameter 10 t119 14 8195 = true := by
  decide +kernel

private theorem ready188 : Terms.ready parameter 10 t144 17 8198 = true := by
  decide +kernel

private theorem node189 :
    Terms.nodeReady .times parameter 10 t115 t144 15 8196 = true := by
  decide +kernel
private theorem ready189 : Terms.ready parameter 10 t145 15 8196 = true :=
  mulReady ready170 ready188 node189

private theorem node190 :
    Terms.nodeReady .plus parameter 10 t119 t145 13 8194 = true := by
  decide +kernel
private theorem ready190 : Terms.ready parameter 10 t146 13 8194 = true :=
  addReady ready187 ready189 node190

private theorem node191 :
    Terms.nodeReady .power parameter 10 t117 t146 11 8192 = true := by
  decide +kernel
private theorem ready191 : Terms.ready parameter 10 t147 11 8192 = true :=
  powReady ready166 ready190 node191

private theorem ready192 : Terms.ready parameter 9 t105 9 8192 = true := by
  decide +kernel

private theorem node193 :
    Terms.nodeReady .plus parameter 11 t130 t149 17 8197 = true := by
  decide +kernel
private theorem ready193 : Terms.ready parameter 11 t160 17 8197 = true :=
  addReady ready146 ready180 node193

private theorem node194 :
    Terms.nodeReady .power parameter 11 t129 t160 15 8195 = true := by
  decide +kernel
private theorem ready194 : Terms.ready parameter 11 t161 15 8195 = true :=
  powReady ready145 ready193 node194

private theorem ready195 : Terms.ready parameter 11 t162 17 8197 = true := by
  decide +kernel

private theorem node196 :
    Terms.nodeReady .plus parameter 11 t162 t137 16 8196 = true := by
  decide +kernel
private theorem ready196 : Terms.ready parameter 11 t163 16 8196 = true :=
  addReady ready195 ready158 node196

private theorem node197 :
    Terms.nodeReady .times parameter 11 t161 t163 14 8194 = true := by
  decide +kernel
private theorem ready197 : Terms.ready parameter 11 t164 14 8194 = true :=
  mulReady ready194 ready196 node197

private theorem node198 :
    Terms.nodeReady .plus parameter 11 t124 t164 12 8192 = true := by
  decide +kernel
private theorem ready198 : Terms.ready parameter 11 t165 12 8192 = true :=
  addReady ready140 ready197 node198

private theorem node199 :
    Terms.nodeReady .plus parameter 10 t118 t145 13 8194 = true := by
  decide +kernel
private theorem ready199 : Terms.ready parameter 10 t158 13 8194 = true :=
  addReady ready167 ready189 node199

private theorem node200 :
    Terms.nodeReady .power parameter 10 t117 t158 11 8192 = true := by
  decide +kernel
private theorem ready200 : Terms.ready parameter 10 t159 11 8192 = true :=
  powReady ready166 ready199 node200

private theorem ready201 : Terms.ready parameter 9 t106 9 8192 = true := by
  decide +kernel

private theorem ready202 : Terms.ready parameter 11 t135 18 8198 = true := by
  decide +kernel

private theorem node203 :
    Terms.nodeReady .plus parameter 11 t135 t149 17 8197 = true := by
  decide +kernel
private theorem ready203 : Terms.ready parameter 11 t171 17 8197 = true :=
  addReady ready202 ready180 node203

private theorem node204 :
    Terms.nodeReady .power parameter 11 t129 t171 15 8195 = true := by
  decide +kernel
private theorem ready204 : Terms.ready parameter 11 t172 15 8195 = true :=
  powReady ready145 ready203 node204

private theorem ready205 : Terms.ready parameter 11 t173 17 8197 = true := by
  decide +kernel

private theorem node206 :
    Terms.nodeReady .plus parameter 11 t173 t137 16 8196 = true := by
  decide +kernel
private theorem ready206 : Terms.ready parameter 11 t174 16 8196 = true :=
  addReady ready205 ready158 node206

private theorem node207 :
    Terms.nodeReady .times parameter 11 t172 t174 14 8194 = true := by
  decide +kernel
private theorem ready207 : Terms.ready parameter 11 t175 14 8194 = true :=
  mulReady ready204 ready206 node207

private theorem node208 :
    Terms.nodeReady .plus parameter 11 t124 t175 12 8192 = true := by
  decide +kernel
private theorem ready208 : Terms.ready parameter 11 t176 12 8192 = true :=
  addReady ready140 ready207 node208

private theorem ready209 : Terms.ready parameter 10 t168 14 8195 = true := by
  decide +kernel

private theorem node210 :
    Terms.nodeReady .plus parameter 10 t168 t145 13 8194 = true := by
  decide +kernel
private theorem ready210 : Terms.ready parameter 10 t169 13 8194 = true :=
  addReady ready209 ready189 node210

private theorem node211 :
    Terms.nodeReady .power parameter 10 t117 t169 11 8192 = true := by
  decide +kernel
private theorem ready211 : Terms.ready parameter 10 t170 11 8192 = true :=
  powReady ready166 ready210 node211

private theorem ready212 : Terms.ready parameter 11 t162 18 8198 = true := by
  decide +kernel

private theorem ready213 : Terms.ready parameter 11 t152 21 8201 = true := by
  decide +kernel

private theorem node214 :
    Terms.nodeReady .times parameter 11 t127 t152 19 8199 = true := by
  decide +kernel
private theorem ready214 : Terms.ready parameter 11 t185 19 8199 = true :=
  mulReady ready149 ready213 node214

private theorem node215 :
    Terms.nodeReady .plus parameter 11 t162 t185 17 8197 = true := by
  decide +kernel
private theorem ready215 : Terms.ready parameter 11 t186 17 8197 = true :=
  addReady ready212 ready214 node215

private theorem node216 :
    Terms.nodeReady .power parameter 11 t129 t186 15 8195 = true := by
  decide +kernel
private theorem ready216 : Terms.ready parameter 11 t187 15 8195 = true :=
  powReady ready145 ready215 node216

private theorem node217 :
    Terms.nodeReady .times parameter 11 t187 t174 14 8194 = true := by
  decide +kernel
private theorem ready217 : Terms.ready parameter 11 t188 14 8194 = true :=
  mulReady ready216 ready206 node217

private theorem node218 :
    Terms.nodeReady .plus parameter 11 t124 t188 12 8192 = true := by
  decide +kernel
private theorem ready218 : Terms.ready parameter 11 t189 12 8192 = true :=
  addReady ready140 ready217 node218

private theorem ready219 : Terms.ready parameter 10 t180 14 8195 = true := by
  decide +kernel

private theorem ready220 : Terms.ready parameter 10 t181 17 8198 = true := by
  decide +kernel

private theorem node221 :
    Terms.nodeReady .times parameter 10 t115 t181 15 8196 = true := by
  decide +kernel
private theorem ready221 : Terms.ready parameter 10 t182 15 8196 = true :=
  mulReady ready170 ready220 node221

private theorem node222 :
    Terms.nodeReady .plus parameter 10 t180 t182 13 8194 = true := by
  decide +kernel
private theorem ready222 : Terms.ready parameter 10 t183 13 8194 = true :=
  addReady ready219 ready221 node222

private theorem node223 :
    Terms.nodeReady .power parameter 10 t117 t183 11 8192 = true := by
  decide +kernel
private theorem ready223 : Terms.ready parameter 10 t184 11 8192 = true :=
  powReady ready166 ready222 node223

private theorem ready224 : Terms.ready parameter 8 t190 10 8193 = true := by
  decide +kernel

private theorem ready225 : Terms.ready parameter 8 t191 11 8194 = true := by
  decide +kernel

private theorem node226 :
    Terms.nodeReady .power parameter 8 t190 t191 9 8192 = true := by
  decide +kernel
private theorem ready226 : Terms.ready parameter 8 t192 9 8192 = true :=
  powReady ready224 ready225 node226

private theorem ready227 : Terms.ready parameter 7 t065 9 8193 = true := by
  decide +kernel

private theorem ready228 : Terms.ready parameter 7 t066 10 8194 = true := by
  decide +kernel

private theorem node229 :
    Terms.nodeReady .power parameter 7 t065 t066 8 8192 = true := by
  decide +kernel
private theorem ready229 : Terms.ready parameter 7 t067 8 8192 = true :=
  powReady ready227 ready228 node229

private theorem ready230 : Terms.ready parameter 6 t053 8 8193 = true := by
  decide +kernel

private theorem ready231 : Terms.ready parameter 6 t054 9 8194 = true := by
  decide +kernel

private theorem node232 :
    Terms.nodeReady .power parameter 6 t053 t054 7 8192 = true := by
  decide +kernel
private theorem ready232 : Terms.ready parameter 6 t055 7 8192 = true :=
  powReady ready230 ready231 node232

private theorem ready233 : Terms.ready parameter 5 t029 7 8193 = true := by
  decide +kernel

private theorem ready234 : Terms.ready parameter 5 t030 8 8194 = true := by
  decide +kernel

private theorem node235 :
    Terms.nodeReady .power parameter 5 t029 t030 6 8192 = true := by
  decide +kernel
private theorem ready235 : Terms.ready parameter 5 t031 6 8192 = true :=
  powReady ready233 ready234 node235

private theorem ready236 : Terms.ready parameter 2 t003 3 8193 = true := by
  decide +kernel

private theorem ready237 : Terms.ready parameter 2 t001 4 8194 = true := by
  decide +kernel

private theorem node238 :
    Terms.nodeReady .power parameter 2 t003 t001 2 8192 = true := by
  decide +kernel
private theorem ready238 : Terms.ready parameter 2 t004 2 8192 = true :=
  powReady ready236 ready237 node238

/- These are actual proof trees, obtained from the checked syntax. -/
private def facts000 : Terms.Facts parameter 3 t006 3 8192 :=
  Terms.ofReady parameter 3 t006 3 8192 ready000

private def facts001 : Terms.Facts parameter 3 t007 4 8192 :=
  Terms.ofReady parameter 3 t007 4 8192 ready001

private def facts006 : Terms.Facts parameter 3 t013 4 8192 :=
  Terms.ofReady parameter 3 t013 4 8192 ready006

private def facts007 : Terms.Facts parameter 5 t027 5 8192 :=
  Terms.ofReady parameter 5 t027 5 8192 ready007

private def facts028 : Terms.Facts parameter 5 t043 6 8192 :=
  Terms.ofReady parameter 5 t043 6 8192 ready028

private def facts041 : Terms.Facts parameter 4 t026 5 8192 :=
  Terms.ofReady parameter 4 t026 5 8192 ready041

private def facts043 : Terms.Facts parameter 3 t017 4 8192 :=
  Terms.ofReady parameter 3 t017 4 8192 ready043

private def facts046 : Terms.Facts parameter 2 t005 3 8192 :=
  Terms.ofReady parameter 2 t005 3 8192 ready046

private def facts047 : Terms.Facts parameter 2 t044 2 8192 :=
  Terms.ofReady parameter 2 t044 2 8192 ready047

private def facts048 : Terms.Facts parameter 2 t001 3 8192 :=
  Terms.ofReady parameter 2 t001 3 8192 ready048

private def facts049 : Terms.Facts parameter 2 t002 2 8192 :=
  Terms.ofReady parameter 2 t002 2 8192 ready049

private def facts062 : Terms.Facts parameter 2 t048 3 8192 :=
  Terms.ofReady parameter 2 t048 3 8192 ready062

private def facts063 : Terms.Facts parameter 5 t028 5 8192 :=
  Terms.ofReady parameter 5 t028 5 8192 ready063

private def facts068 : Terms.Facts parameter 5 t033 6 8192 :=
  Terms.ofReady parameter 5 t033 6 8192 ready068

private def facts069 : Terms.Facts parameter 7 t063 7 8192 :=
  Terms.ofReady parameter 7 t063 7 8192 ready069

private def facts091 : Terms.Facts parameter 7 t080 8 8192 :=
  Terms.ofReady parameter 7 t080 8 8192 ready091

private def facts104 : Terms.Facts parameter 6 t062 7 8192 :=
  Terms.ofReady parameter 6 t062 7 8192 ready104

private def facts106 : Terms.Facts parameter 5 t052 6 8192 :=
  Terms.ofReady parameter 5 t052 6 8192 ready106

private def facts109 : Terms.Facts parameter 4 t020 5 8192 :=
  Terms.ofReady parameter 4 t020 5 8192 ready109

private def facts112 : Terms.Facts parameter 3 t010 4 8192 :=
  Terms.ofReady parameter 3 t010 4 8192 ready112

private def facts114 : Terms.Facts parameter 2 t004 3 8192 :=
  Terms.ofReady parameter 2 t004 3 8192 ready114

private def facts117 : Terms.Facts parameter 3 t081 3 8192 :=
  Terms.ofReady parameter 3 t081 3 8192 ready117

private def facts126 : Terms.Facts parameter 5 t093 6 8192 :=
  Terms.ofReady parameter 5 t093 6 8192 ready126

private def facts130 : Terms.Facts parameter 4 t087 5 8192 :=
  Terms.ofReady parameter 4 t087 5 8192 ready130

private def facts132 : Terms.Facts parameter 5 t095 6 8192 :=
  Terms.ofReady parameter 5 t095 6 8192 ready132

private def facts133 : Terms.Facts parameter 9 t103 9 8192 :=
  Terms.ofReady parameter 9 t103 9 8192 ready133

private def facts138 : Terms.Facts parameter 9 t108 10 8192 :=
  Terms.ofReady parameter 9 t108 10 8192 ready138

private def facts139 : Terms.Facts parameter 11 t123 11 8192 :=
  Terms.ofReady parameter 11 t123 11 8192 ready139

private def facts161 : Terms.Facts parameter 11 t140 12 8192 :=
  Terms.ofReady parameter 11 t140 12 8192 ready161

private def facts174 : Terms.Facts parameter 10 t122 11 8192 :=
  Terms.ofReady parameter 10 t122 11 8192 ready174

private def facts176 : Terms.Facts parameter 9 t112 10 8192 :=
  Terms.ofReady parameter 9 t112 10 8192 ready176

private def facts177 : Terms.Facts parameter 9 t104 9 8192 :=
  Terms.ofReady parameter 9 t104 9 8192 ready177

private def facts186 : Terms.Facts parameter 11 t155 12 8192 :=
  Terms.ofReady parameter 11 t155 12 8192 ready186

private def facts191 : Terms.Facts parameter 10 t147 11 8192 :=
  Terms.ofReady parameter 10 t147 11 8192 ready191

private def facts192 : Terms.Facts parameter 9 t105 9 8192 :=
  Terms.ofReady parameter 9 t105 9 8192 ready192

private def facts198 : Terms.Facts parameter 11 t165 12 8192 :=
  Terms.ofReady parameter 11 t165 12 8192 ready198

private def facts200 : Terms.Facts parameter 10 t159 11 8192 :=
  Terms.ofReady parameter 10 t159 11 8192 ready200

private def facts201 : Terms.Facts parameter 9 t106 9 8192 :=
  Terms.ofReady parameter 9 t106 9 8192 ready201

private def facts208 : Terms.Facts parameter 11 t176 12 8192 :=
  Terms.ofReady parameter 11 t176 12 8192 ready208

private def facts211 : Terms.Facts parameter 10 t170 11 8192 :=
  Terms.ofReady parameter 10 t170 11 8192 ready211

private def facts218 : Terms.Facts parameter 11 t189 12 8192 :=
  Terms.ofReady parameter 11 t189 12 8192 ready218

private def facts223 : Terms.Facts parameter 10 t184 11 8192 :=
  Terms.ofReady parameter 10 t184 11 8192 ready223

private def facts226 : Terms.Facts parameter 8 t192 9 8192 :=
  Terms.ofReady parameter 8 t192 9 8192 ready226

private def facts229 : Terms.Facts parameter 7 t067 8 8192 :=
  Terms.ofReady parameter 7 t067 8 8192 ready229

private def facts232 : Terms.Facts parameter 6 t055 7 8192 :=
  Terms.ofReady parameter 6 t055 7 8192 ready232

private def facts235 : Terms.Facts parameter 5 t031 6 8192 :=
  Terms.ofReady parameter 5 t031 6 8192 ready235

private def facts238 : Terms.Facts parameter 2 t004 2 8192 :=
  Terms.ofReady parameter 2 t004 2 8192 ready238

private theorem outside041 :
    (formalValue parameter 4 t026 5).occurs 4 = false := by
  decide +kernel

private theorem outside043 :
    (formalValue parameter 3 t017 4).occurs 3 = false := by
  decide +kernel

private theorem outside046 :
    (formalValue parameter 2 t005 3).occurs 2 = false := by
  decide +kernel

private theorem bound046 :
    (formalValue parameter 2 t005 3).bound ≤ 8192 := by
  decide +kernel

private theorem outside104 :
    (formalValue parameter 6 t062 7).occurs 6 = false := by
  decide +kernel

private theorem outside106 :
    (formalValue parameter 5 t052 6).occurs 5 = false := by
  decide +kernel

private theorem outside109 :
    (formalValue parameter 4 t020 5).occurs 4 = false := by
  decide +kernel

private theorem bound109 :
    (formalValue parameter 4 t020 5).bound ≤ 8192 := by
  decide +kernel

private theorem outside112 :
    (formalValue parameter 3 t010 4).occurs 3 = false := by
  decide +kernel

private theorem bound112 :
    (formalValue parameter 3 t010 4).bound ≤ 8192 := by
  decide +kernel

private theorem outside114 :
    (formalValue parameter 2 t004 3).occurs 2 = false := by
  decide +kernel

private theorem bound114 :
    (formalValue parameter 2 t004 3).bound ≤ 8192 := by
  decide +kernel

private theorem outside130 :
    (formalValue parameter 4 t087 5).occurs 4 = false := by
  decide +kernel

private theorem outside174 :
    (formalValue parameter 10 t122 11).occurs 10 = false := by
  decide +kernel

private theorem outside176 :
    (formalValue parameter 9 t112 10).occurs 9 = false := by
  decide +kernel

private theorem outside191 :
    (formalValue parameter 10 t147 11).occurs 10 = false := by
  decide +kernel

private theorem outside200 :
    (formalValue parameter 10 t159 11).occurs 10 = false := by
  decide +kernel

private theorem outside211 :
    (formalValue parameter 10 t170 11).occurs 10 = false := by
  decide +kernel

private theorem outside223 :
    (formalValue parameter 10 t184 11).occurs 10 = false := by
  decide +kernel

private theorem outside226 :
    (formalValue parameter 8 t192 9).occurs 8 = false := by
  decide +kernel

private theorem outside229 :
    (formalValue parameter 7 t067 8).occurs 7 = false := by
  decide +kernel

private theorem outside232 :
    (formalValue parameter 6 t055 7).occurs 6 = false := by
  decide +kernel

private theorem outside235 :
    (formalValue parameter 5 t031 6).occurs 5 = false := by
  decide +kernel

/- Every natural guard is relocated by its complete closed syntax. -/
private def guard002Forward : Tree (imp (Environment.natural 2) (rawNatural 2 4)) :=
  Operations.place1 2 Operations.naturalReverse (by decide +kernel)

private def guard002Backward : Tree (imp (rawNatural 2 4) (Environment.natural 2)) :=
  Operations.place1 2 Operations.naturalForward (by decide +kernel)

private def guard003Forward : Tree (imp (Environment.natural 3) (rawNatural 3 5)) :=
  Operations.place1 3 Operations.naturalReverse (by decide +kernel)

private def guard003Backward : Tree (imp (rawNatural 3 5) (Environment.natural 3)) :=
  Operations.place1 3 Operations.naturalForward (by decide +kernel)

private def guard004Forward : Tree (imp (Environment.natural 4) (rawNatural 4 6)) :=
  Operations.place1 4 Operations.naturalReverse (by decide +kernel)

private def guard004Backward : Tree (imp (rawNatural 4 6) (Environment.natural 4)) :=
  Operations.place1 4 Operations.naturalForward (by decide +kernel)

private def guard005Forward : Tree (imp (Environment.natural 5) (rawNatural 5 7)) :=
  Operations.place1 5 Operations.naturalReverse (by decide +kernel)

private def guard005Backward : Tree (imp (rawNatural 5 7) (Environment.natural 5)) :=
  Operations.place1 5 Operations.naturalForward (by decide +kernel)

private def guard006Forward : Tree (imp (Environment.natural 6) (rawNatural 6 8)) :=
  Operations.place1 6 Operations.naturalReverse (by decide +kernel)

private def guard006Backward : Tree (imp (rawNatural 6 8) (Environment.natural 6)) :=
  Operations.place1 6 Operations.naturalForward (by decide +kernel)

private def guard007Forward : Tree (imp (Environment.natural 7) (rawNatural 7 9)) :=
  Operations.place1 7 Operations.naturalReverse (by decide +kernel)

private def guard007Backward : Tree (imp (rawNatural 7 9) (Environment.natural 7)) :=
  Operations.place1 7 Operations.naturalForward (by decide +kernel)

private def guard008Forward : Tree (imp (Environment.natural 8) (rawNatural 8 10)) :=
  Operations.place1 8 Operations.naturalReverse (by decide +kernel)

private def guard008Backward : Tree (imp (rawNatural 8 10) (Environment.natural 8)) :=
  Operations.place1 8 Operations.naturalForward (by decide +kernel)

private def guard009Forward : Tree (imp (Environment.natural 9) (rawNatural 9 11)) :=
  Operations.place1 9 Operations.naturalReverse (by decide +kernel)

private def guard009Backward : Tree (imp (rawNatural 9 11) (Environment.natural 9)) :=
  Operations.place1 9 Operations.naturalForward (by decide +kernel)

private def guard010Forward : Tree (imp (Environment.natural 10) (rawNatural 10 12)) :=
  Operations.place1 10 Operations.naturalReverse (by decide +kernel)

private def guard010Backward : Tree (imp (rawNatural 10 12) (Environment.natural 10)) :=
  Operations.place1 10 Operations.naturalForward (by decide +kernel)

private def prefixGuard000Forward : Tree (imp (Environment.natural 0) (rawNatural 0 1)) :=
  Operations.place1 0 Operations.naturalReverse (by decide +kernel)

private def prefixGuard000Backward : Tree (imp (rawNatural 0 1) (Environment.natural 0)) :=
  Operations.place1 0 Operations.naturalForward (by decide +kernel)

private def prefixGuard001Forward : Tree (imp (Environment.natural 1) (rawNatural 1 2)) :=
  Operations.place1 1 Operations.naturalReverse (by decide +kernel)

private def prefixGuard001Backward : Tree (imp (rawNatural 1 2) (Environment.natural 1)) :=
  Operations.place1 1 Operations.naturalForward (by decide +kernel)

/- Each bounded node consumes the true totality/uniqueness facts at its
own graph. The copied graph changes only its free output name. -/
private def matrix000 : MatrixData parameter 3 p000 :=
  MatrixData.membership facts000.comparison facts001.comparison
    (Copies.contextOutside parameter 3 3 (by decide) (by decide))
    (Copies.contextOutside parameter 3 4 (by decide) (by decide))

private def matrix001 : MatrixData parameter 3 p001 :=
  MatrixData.membership facts000.comparison facts006.comparison
    (Copies.contextOutside parameter 3 3 (by decide) (by decide))
    (Copies.contextOutside parameter 3 4 (by decide) (by decide))

private def matrix002 : MatrixData parameter 5 p002 :=
  MatrixData.equality facts007.comparison facts028.comparison
    (Copies.contextOutside parameter 5 5 (by decide) (by decide))
    (Copies.contextOutside parameter 5 6 (by decide) (by decide))

private def matrix003 : MatrixData parameter 4 p003 :=
  MatrixData.existential
    (Copies.scope parameter 4 p002 (formalValue parameter 4 t026 5) (by decide) outside041)
    (Copies.contextOutside parameter 4 4 (by decide) (by decide))
    (Copies.contextOutside parameter 4 5 (by decide) (by decide))
    facts041.comparison matrix002 guard004Forward guard004Backward

private def matrix004 : MatrixData parameter 3 p004 :=
  MatrixData.existential
    (Copies.scope parameter 3 p003 (formalValue parameter 3 t017 4) (by decide) outside043)
    (Copies.contextOutside parameter 3 3 (by decide) (by decide))
    (Copies.contextOutside parameter 3 4 (by decide) (by decide))
    facts043.comparison matrix003 guard003Forward guard003Backward

private def matrix005 : MatrixData parameter 3 p005 :=
  MatrixData.conjunction matrix001 matrix004

private def matrix006 : MatrixData parameter 3 p006 :=
  MatrixData.negation matrix005

private def matrix007 : MatrixData parameter 3 p007 :=
  MatrixData.implication matrix000 matrix006

private def matrix008 : MatrixData parameter 2 p008 :=
  MatrixData.universal 8192 ((formalValue parameter 2 t005 3).change 3 8192)
    (Copies.scopeCopy parameter 2 8192 p007 (formalValue parameter 2 t005 3)
      (by decide) outside046 bound046 (by decide))
    facts046.comparison matrix007 guard002Forward guard002Backward
    (Terms.total facts046 (Copies.contextOutside parameter 2 3 (by decide) (by decide)))
    facts046.unique

private def matrix009 : MatrixData parameter 2 p009 :=
  MatrixData.membership facts047.comparison facts048.comparison
    (Copies.contextOutside parameter 2 2 (by decide) (by decide))
    (Copies.contextOutside parameter 2 3 (by decide) (by decide))

private def matrix010 : MatrixData parameter 2 p010 :=
  MatrixData.membership facts049.comparison facts062.comparison
    (Copies.contextOutside parameter 2 2 (by decide) (by decide))
    (Copies.contextOutside parameter 2 3 (by decide) (by decide))

private def matrix011 : MatrixData parameter 5 p011 :=
  MatrixData.membership facts063.comparison facts068.comparison
    (Copies.contextOutside parameter 5 5 (by decide) (by decide))
    (Copies.contextOutside parameter 5 6 (by decide) (by decide))

private def matrix012 : MatrixData parameter 7 p012 :=
  MatrixData.equality facts069.comparison facts091.comparison
    (Copies.contextOutside parameter 7 7 (by decide) (by decide))
    (Copies.contextOutside parameter 7 8 (by decide) (by decide))

private def matrix013 : MatrixData parameter 6 p013 :=
  MatrixData.existential
    (Copies.scope parameter 6 p012 (formalValue parameter 6 t062 7) (by decide) outside104)
    (Copies.contextOutside parameter 6 6 (by decide) (by decide))
    (Copies.contextOutside parameter 6 7 (by decide) (by decide))
    facts104.comparison matrix012 guard006Forward guard006Backward

private def matrix014 : MatrixData parameter 5 p014 :=
  MatrixData.existential
    (Copies.scope parameter 5 p013 (formalValue parameter 5 t052 6) (by decide) outside106)
    (Copies.contextOutside parameter 5 5 (by decide) (by decide))
    (Copies.contextOutside parameter 5 6 (by decide) (by decide))
    facts106.comparison matrix013 guard005Forward guard005Backward

private def matrix015 : MatrixData parameter 5 p015 :=
  MatrixData.conjunction matrix011 matrix014

private def matrix016 : MatrixData parameter 4 p016 :=
  MatrixData.existential
    (Copies.scope parameter 4 p015 (formalValue parameter 4 t020 5) (by decide) outside109)
    (Copies.contextOutside parameter 4 4 (by decide) (by decide))
    (Copies.contextOutside parameter 4 5 (by decide) (by decide))
    facts109.comparison matrix015 guard004Forward guard004Backward

private def matrix017 : MatrixData parameter 3 p017 :=
  MatrixData.universal 8192 ((formalValue parameter 3 t010 4).change 4 8192)
    (Copies.scopeCopy parameter 3 8192 p016 (formalValue parameter 3 t010 4)
      (by decide) outside112 bound112 (by decide))
    facts112.comparison matrix016 guard003Forward guard003Backward
    (Terms.total facts112 (Copies.contextOutside parameter 3 4 (by decide) (by decide)))
    facts112.unique

private def matrix018 : MatrixData parameter 2 p018 :=
  MatrixData.universal 8192 ((formalValue parameter 2 t004 3).change 3 8192)
    (Copies.scopeCopy parameter 2 8192 p017 (formalValue parameter 2 t004 3)
      (by decide) outside114 bound114 (by decide))
    facts114.comparison matrix017 guard002Forward guard002Backward
    (Terms.total facts114 (Copies.contextOutside parameter 2 3 (by decide) (by decide)))
    facts114.unique

private def matrix019 : MatrixData parameter 3 p019 :=
  MatrixData.membership facts117.comparison facts112.comparison
    (Copies.contextOutside parameter 3 3 (by decide) (by decide))
    (Copies.contextOutside parameter 3 4 (by decide) (by decide))

private def matrix020 : MatrixData parameter 3 p020 :=
  MatrixData.membership facts117.comparison facts006.comparison
    (Copies.contextOutside parameter 3 3 (by decide) (by decide))
    (Copies.contextOutside parameter 3 4 (by decide) (by decide))

private def matrix021 : MatrixData parameter 5 p021 :=
  MatrixData.equality facts007.comparison facts126.comparison
    (Copies.contextOutside parameter 5 5 (by decide) (by decide))
    (Copies.contextOutside parameter 5 6 (by decide) (by decide))

private def matrix022 : MatrixData parameter 4 p022 :=
  MatrixData.existential
    (Copies.scope parameter 4 p021 (formalValue parameter 4 t087 5) (by decide) outside130)
    (Copies.contextOutside parameter 4 4 (by decide) (by decide))
    (Copies.contextOutside parameter 4 5 (by decide) (by decide))
    facts130.comparison matrix021 guard004Forward guard004Backward

private def matrix023 : MatrixData parameter 3 p023 :=
  MatrixData.existential
    (Copies.scope parameter 3 p022 (formalValue parameter 3 t017 4) (by decide) outside043)
    (Copies.contextOutside parameter 3 3 (by decide) (by decide))
    (Copies.contextOutside parameter 3 4 (by decide) (by decide))
    facts043.comparison matrix022 guard003Forward guard003Backward

private def matrix024 : MatrixData parameter 3 p024 :=
  MatrixData.conjunction matrix020 matrix023

private def matrix025 : MatrixData parameter 3 p025 :=
  MatrixData.implication matrix019 matrix024

private def matrix026 : MatrixData parameter 3 p026 :=
  MatrixData.equality facts117.comparison facts112.comparison
    (Copies.contextOutside parameter 3 3 (by decide) (by decide))
    (Copies.contextOutside parameter 3 4 (by decide) (by decide))

private def matrix027 : MatrixData parameter 5 p027 :=
  MatrixData.equality facts007.comparison facts132.comparison
    (Copies.contextOutside parameter 5 5 (by decide) (by decide))
    (Copies.contextOutside parameter 5 6 (by decide) (by decide))

private def matrix028 : MatrixData parameter 4 p028 :=
  MatrixData.existential
    (Copies.scope parameter 4 p027 (formalValue parameter 4 t087 5) (by decide) outside130)
    (Copies.contextOutside parameter 4 4 (by decide) (by decide))
    (Copies.contextOutside parameter 4 5 (by decide) (by decide))
    facts130.comparison matrix027 guard004Forward guard004Backward

private def matrix029 : MatrixData parameter 3 p029 :=
  MatrixData.existential
    (Copies.scope parameter 3 p028 (formalValue parameter 3 t017 4) (by decide) outside043)
    (Copies.contextOutside parameter 3 3 (by decide) (by decide))
    (Copies.contextOutside parameter 3 4 (by decide) (by decide))
    facts043.comparison matrix028 guard003Forward guard003Backward

private def matrix030 : MatrixData parameter 3 p030 :=
  MatrixData.conjunction matrix001 matrix029

private def matrix031 : MatrixData parameter 3 p031 :=
  MatrixData.implication matrix026 matrix030

private def matrix032 : MatrixData parameter 3 p032 :=
  MatrixData.conjunction matrix025 matrix031

private def matrix033 : MatrixData parameter 2 p033 :=
  MatrixData.universal 8192 ((formalValue parameter 2 t004 3).change 3 8192)
    (Copies.scopeCopy parameter 2 8192 p032 (formalValue parameter 2 t004 3)
      (by decide) outside114 bound114 (by decide))
    facts114.comparison matrix032 guard002Forward guard002Backward
    (Terms.total facts114 (Copies.contextOutside parameter 2 3 (by decide) (by decide)))
    facts114.unique

private def matrix034 : MatrixData parameter 9 p034 :=
  MatrixData.membership facts133.comparison facts138.comparison
    (Copies.contextOutside parameter 9 9 (by decide) (by decide))
    (Copies.contextOutside parameter 9 10 (by decide) (by decide))

private def matrix035 : MatrixData parameter 11 p035 :=
  MatrixData.equality facts139.comparison facts161.comparison
    (Copies.contextOutside parameter 11 11 (by decide) (by decide))
    (Copies.contextOutside parameter 11 12 (by decide) (by decide))

private def matrix036 : MatrixData parameter 10 p036 :=
  MatrixData.existential
    (Copies.scope parameter 10 p035 (formalValue parameter 10 t122 11) (by decide) outside174)
    (Copies.contextOutside parameter 10 10 (by decide) (by decide))
    (Copies.contextOutside parameter 10 11 (by decide) (by decide))
    facts174.comparison matrix035 guard010Forward guard010Backward

private def matrix037 : MatrixData parameter 9 p037 :=
  MatrixData.existential
    (Copies.scope parameter 9 p036 (formalValue parameter 9 t112 10) (by decide) outside176)
    (Copies.contextOutside parameter 9 9 (by decide) (by decide))
    (Copies.contextOutside parameter 9 10 (by decide) (by decide))
    facts176.comparison matrix036 guard009Forward guard009Backward

private def matrix038 : MatrixData parameter 9 p038 :=
  MatrixData.conjunction matrix034 matrix037

private def matrix039 : MatrixData parameter 9 p039 :=
  MatrixData.membership facts177.comparison facts138.comparison
    (Copies.contextOutside parameter 9 9 (by decide) (by decide))
    (Copies.contextOutside parameter 9 10 (by decide) (by decide))

private def matrix040 : MatrixData parameter 11 p040 :=
  MatrixData.equality facts139.comparison facts186.comparison
    (Copies.contextOutside parameter 11 11 (by decide) (by decide))
    (Copies.contextOutside parameter 11 12 (by decide) (by decide))

private def matrix041 : MatrixData parameter 10 p041 :=
  MatrixData.existential
    (Copies.scope parameter 10 p040 (formalValue parameter 10 t147 11) (by decide) outside191)
    (Copies.contextOutside parameter 10 10 (by decide) (by decide))
    (Copies.contextOutside parameter 10 11 (by decide) (by decide))
    facts191.comparison matrix040 guard010Forward guard010Backward

private def matrix042 : MatrixData parameter 9 p042 :=
  MatrixData.existential
    (Copies.scope parameter 9 p041 (formalValue parameter 9 t112 10) (by decide) outside176)
    (Copies.contextOutside parameter 9 9 (by decide) (by decide))
    (Copies.contextOutside parameter 9 10 (by decide) (by decide))
    facts176.comparison matrix041 guard009Forward guard009Backward

private def matrix043 : MatrixData parameter 9 p043 :=
  MatrixData.conjunction matrix039 matrix042

private def matrix044 : MatrixData parameter 9 p044 :=
  MatrixData.membership facts192.comparison facts138.comparison
    (Copies.contextOutside parameter 9 9 (by decide) (by decide))
    (Copies.contextOutside parameter 9 10 (by decide) (by decide))

private def matrix045 : MatrixData parameter 11 p045 :=
  MatrixData.equality facts139.comparison facts198.comparison
    (Copies.contextOutside parameter 11 11 (by decide) (by decide))
    (Copies.contextOutside parameter 11 12 (by decide) (by decide))

private def matrix046 : MatrixData parameter 10 p046 :=
  MatrixData.existential
    (Copies.scope parameter 10 p045 (formalValue parameter 10 t159 11) (by decide) outside200)
    (Copies.contextOutside parameter 10 10 (by decide) (by decide))
    (Copies.contextOutside parameter 10 11 (by decide) (by decide))
    facts200.comparison matrix045 guard010Forward guard010Backward

private def matrix047 : MatrixData parameter 9 p047 :=
  MatrixData.existential
    (Copies.scope parameter 9 p046 (formalValue parameter 9 t112 10) (by decide) outside176)
    (Copies.contextOutside parameter 9 9 (by decide) (by decide))
    (Copies.contextOutside parameter 9 10 (by decide) (by decide))
    facts176.comparison matrix046 guard009Forward guard009Backward

private def matrix048 : MatrixData parameter 9 p048 :=
  MatrixData.conjunction matrix044 matrix047

private def matrix049 : MatrixData parameter 9 p049 :=
  MatrixData.membership facts201.comparison facts138.comparison
    (Copies.contextOutside parameter 9 9 (by decide) (by decide))
    (Copies.contextOutside parameter 9 10 (by decide) (by decide))

private def matrix050 : MatrixData parameter 11 p050 :=
  MatrixData.equality facts139.comparison facts208.comparison
    (Copies.contextOutside parameter 11 11 (by decide) (by decide))
    (Copies.contextOutside parameter 11 12 (by decide) (by decide))

private def matrix051 : MatrixData parameter 10 p051 :=
  MatrixData.existential
    (Copies.scope parameter 10 p050 (formalValue parameter 10 t170 11) (by decide) outside211)
    (Copies.contextOutside parameter 10 10 (by decide) (by decide))
    (Copies.contextOutside parameter 10 11 (by decide) (by decide))
    facts211.comparison matrix050 guard010Forward guard010Backward

private def matrix052 : MatrixData parameter 9 p052 :=
  MatrixData.existential
    (Copies.scope parameter 9 p051 (formalValue parameter 9 t112 10) (by decide) outside176)
    (Copies.contextOutside parameter 9 9 (by decide) (by decide))
    (Copies.contextOutside parameter 9 10 (by decide) (by decide))
    facts176.comparison matrix051 guard009Forward guard009Backward

private def matrix053 : MatrixData parameter 9 p053 :=
  MatrixData.conjunction matrix049 matrix052

private def matrix054 : MatrixData parameter 11 p054 :=
  MatrixData.equality facts139.comparison facts218.comparison
    (Copies.contextOutside parameter 11 11 (by decide) (by decide))
    (Copies.contextOutside parameter 11 12 (by decide) (by decide))

private def matrix055 : MatrixData parameter 10 p055 :=
  MatrixData.existential
    (Copies.scope parameter 10 p054 (formalValue parameter 10 t184 11) (by decide) outside223)
    (Copies.contextOutside parameter 10 10 (by decide) (by decide))
    (Copies.contextOutside parameter 10 11 (by decide) (by decide))
    facts223.comparison matrix054 guard010Forward guard010Backward

private def matrix056 : MatrixData parameter 9 p056 :=
  MatrixData.existential
    (Copies.scope parameter 9 p055 (formalValue parameter 9 t112 10) (by decide) outside176)
    (Copies.contextOutside parameter 9 9 (by decide) (by decide))
    (Copies.contextOutside parameter 9 10 (by decide) (by decide))
    facts176.comparison matrix055 guard009Forward guard009Backward

private def matrix057 : MatrixData parameter 9 p057 :=
  MatrixData.conjunction matrix049 matrix056

private def matrix058 : MatrixData parameter 9 p058 :=
  MatrixData.conjunction matrix053 matrix057

private def matrix059 : MatrixData parameter 9 p059 :=
  MatrixData.conjunction matrix048 matrix058

private def matrix060 : MatrixData parameter 9 p060 :=
  MatrixData.conjunction matrix043 matrix059

private def matrix061 : MatrixData parameter 9 p061 :=
  MatrixData.conjunction matrix038 matrix060

private def matrix062 : MatrixData parameter 8 p062 :=
  MatrixData.existential
    (Copies.scope parameter 8 p061 (formalValue parameter 8 t192 9) (by decide) outside226)
    (Copies.contextOutside parameter 8 8 (by decide) (by decide))
    (Copies.contextOutside parameter 8 9 (by decide) (by decide))
    facts226.comparison matrix061 guard008Forward guard008Backward

private def matrix063 : MatrixData parameter 7 p063 :=
  MatrixData.existential
    (Copies.scope parameter 7 p062 (formalValue parameter 7 t067 8) (by decide) outside229)
    (Copies.contextOutside parameter 7 7 (by decide) (by decide))
    (Copies.contextOutside parameter 7 8 (by decide) (by decide))
    facts229.comparison matrix062 guard007Forward guard007Backward

private def matrix064 : MatrixData parameter 6 p064 :=
  MatrixData.existential
    (Copies.scope parameter 6 p063 (formalValue parameter 6 t055 7) (by decide) outside232)
    (Copies.contextOutside parameter 6 6 (by decide) (by decide))
    (Copies.contextOutside parameter 6 7 (by decide) (by decide))
    facts232.comparison matrix063 guard006Forward guard006Backward

private def matrix065 : MatrixData parameter 5 p065 :=
  MatrixData.existential
    (Copies.scope parameter 5 p064 (formalValue parameter 5 t031 6) (by decide) outside235)
    (Copies.contextOutside parameter 5 5 (by decide) (by decide))
    (Copies.contextOutside parameter 5 6 (by decide) (by decide))
    facts235.comparison matrix064 guard005Forward guard005Backward

private def matrix066 : MatrixData parameter 4 p066 :=
  MatrixData.universal 8192 ((formalValue parameter 4 t020 5).change 5 8192)
    (Copies.scopeCopy parameter 4 8192 p065 (formalValue parameter 4 t020 5)
      (by decide) outside109 bound109 (by decide))
    facts109.comparison matrix065 guard004Forward guard004Backward
    (Terms.total facts109 (Copies.contextOutside parameter 4 5 (by decide) (by decide)))
    facts109.unique

private def matrix067 : MatrixData parameter 3 p067 :=
  MatrixData.universal 8192 ((formalValue parameter 3 t010 4).change 4 8192)
    (Copies.scopeCopy parameter 3 8192 p066 (formalValue parameter 3 t010 4)
      (by decide) outside112 bound112 (by decide))
    facts112.comparison matrix066 guard003Forward guard003Backward
    (Terms.total facts112 (Copies.contextOutside parameter 3 4 (by decide) (by decide)))
    facts112.unique

private def matrix068 : MatrixData parameter 2 p068 :=
  MatrixData.universal 8192 ((formalValue parameter 2 t004 3).change 3 8192)
    (Copies.scopeCopy parameter 2 8192 p067 (formalValue parameter 2 t004 3)
      (by decide) outside114 bound114 (by decide))
    facts114.comparison matrix067 guard002Forward guard002Backward
    (Terms.total facts114 (Copies.contextOutside parameter 2 3 (by decide) (by decide)))
    facts114.unique

private def matrix069 : MatrixData parameter 2 p069 :=
  MatrixData.conjunction matrix033 matrix068

private def matrix070 : MatrixData parameter 2 p070 :=
  MatrixData.conjunction matrix018 matrix069

private def matrix071 : MatrixData parameter 2 p071 :=
  MatrixData.membership facts238.comparison facts046.comparison
    (Copies.contextOutside parameter 2 2 (by decide) (by decide))
    (Copies.contextOutside parameter 2 3 (by decide) (by decide))

private def matrix072 : MatrixData parameter 2 p072 :=
  MatrixData.negation matrix071

private def matrix073 : MatrixData parameter 2 p073 :=
  MatrixData.conjunction matrix072 matrix008

private def matrix074 : MatrixData parameter 2 p074 :=
  MatrixData.conjunction matrix070 matrix073

private def matrix075 : MatrixData parameter 2 p075 :=
  MatrixData.conjunction matrix010 matrix074

private def matrix076 : MatrixData parameter 2 p076 :=
  MatrixData.conjunction matrix009 matrix075

private def matrixData : MatrixData parameter 2 Laver.Arith.matrix :=
  matrixSame ▸ matrix076

/-- No term, natural-guard, totality or uniqueness input remains. -/
def data : BlockData parameter Laver.Arith.matrix 0 2 :=
  BlockData.next
    (BlockData.next (BlockData.matrix matrixData)
      (Copies.contextOutside parameter 1 1 (by decide) (by decide)) prefixGuard001Forward prefixGuard001Backward)
    (Copies.contextOutside parameter 0 0 (by decide) (by decide)) prefixGuard000Forward prefixGuard000Backward

def comparison : Both (Environment.natural parameter)
    (sourceBody parameter) (fromB (body parameter)) :=
  compareBody parameter data

#print axioms matrixSame
#print axioms data
#print axioms comparison
end LTF.EXPORT.Shared.Fixed
