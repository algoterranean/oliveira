module
public import FeasibleLowerBounds.Ground

/-! Ground instances of the universal VPV axioms and equality laws. No induction or true universal oracle is added. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Ground
def same : {Δ : List Sort2} → TermEnv Γ Δ → TermEnv Γ Δ → F Γ
  | [], .nil, .nil => .eqNum .zero .zero
  | .num :: _, .consNum a s, .consNum b t => .and (.eqNum a b) (same s t)
  | .str :: _, .consStr a s, .consStr b t => .and (.eqStr a b) (same s t)

def strict (a b : N Γ) : F Γ := .and (.leNum a b) (.not (.eqNum a b))
def bi (a b : F Γ) : F Γ := .and (.imp a b) (.imp b a)

inductive Equality : F Γ → Prop
  | nrefl (x) : Equality (.eqNum x x)
  | nsym (x y) : Equality (.imp (.eqNum x y) (.eqNum y x))
  | ntrans (x y z) : Equality (.imp (.eqNum x y) (.imp (.eqNum y z) (.eqNum x z)))
  | srefl (X) : Equality (.eqStr X X)
  | ssym (X Y) : Equality (.imp (.eqStr X Y) (.eqStr Y X))
  | strans (X Y Z) : Equality (.imp (.eqStr X Y) (.imp (.eqStr Y Z) (.eqStr X Z)))
  | add (a b c d) : Equality (.imp (.eqNum a b) (.imp (.eqNum c d) (.eqNum (.add a c) (.add b d))))
  | mul (a b c d) : Equality (.imp (.eqNum a b) (.imp (.eqNum c d) (.eqNum (.mul a c) (.mul b d))))
  | pd (a b) : Equality (.imp (.eqNum a b) (.eqNum (.pd a) (.pd b)))
  | len (X Y) : Equality (.imp (.eqStr X Y) (.eqNum (.len X) (.len Y)))
  | fSE (A B C D) : Equality (.imp (.eqStr A B) (.imp (.eqStr C D) (.eqNum (.fSE A C) (.fSE B D))))
  | bit (X Y a b) : Equality (.imp (.eqStr X Y) (.imp (.eqNum a b) (bi (.bit X a) (.bit Y b))))
  | le (a b c d) : Equality (.imp (.eqNum a b) (.imp (.eqNum c d) (bi (.leNum a c) (.leNum b d))))
  | comp {Δ : List Sort2} (t φ) (x y : TermEnv Γ Δ) :
      Equality (.imp (same x y) (.eqStr (.compStr t φ x) (.compStr t φ y)))
  | min {Δ : List Sort2} (t φ) (x y : TermEnv Γ Δ) :
      Equality (.imp (same x y) (.eqNum (.minNum t φ x) (.minNum t φ y)))
  | recEq {Δ : List Sort2} (G H t a b) (x y : TermEnv Γ Δ) :
      Equality (.imp (.eqNum a b) (.imp (same x y) (.eqStr (.limRec G H t a x) (.limRec G H t b y))))

inductive Basic : F Γ → Prop
  | b1 (x) : Basic (.not (.eqNum (.add x .one) .zero))
  | b2 (x y) : Basic (.imp (.eqNum (.add x .one) (.add y .one)) (.eqNum x y))
  | b3 (x) : Basic (.eqNum (.add x .zero) x)
  | b4 (x y) : Basic (.eqNum (.add x (.add y .one)) (.add (.add x y) .one))
  | b5 (x) : Basic (.eqNum (.mul x .zero) .zero)
  | b6 (x y) : Basic (.eqNum (.mul x (.add y .one)) (.add (.mul x y) x))
  | b7 (x y) : Basic (.imp (.leNum x y) (.imp (.leNum y x) (.eqNum x y)))
  | b8 (x y) : Basic (.leNum x (.add x y))
  | b9 (x) : Basic (.leNum .zero x)
  | b10 (x y) : Basic (.or (.leNum x y) (.leNum y x))
  | b11 (x y) : Basic (bi (.leNum x y) (strict x (.add y .one)))
  | pd0 : Basic (.eqNum (.pd .zero) .zero)
  | pd (x) : Basic (.imp (.not (.eqNum x .zero)) (.eqNum (.add (.pd x) .one) x))
  | l1 (X y) : Basic (.imp (.bit X y) (strict y (.len X)))
  | l2 (X y) : Basic (.imp (.eqNum (.add y .one) (.len X)) (.bit X y))
  | seLe (X Y) : Basic (.leNum (.fSE X Y) (.len X))
  | diff (X Y) : Basic (.imp (strict (.fSE X Y) (.len X))
      (.not (bi (.bit X (.fSE X Y)) (.bit Y (.fSE X Y)))))
  | prior (X Y z) : Basic (.imp (strict z (.fSE X Y)) (bi (.bit X z) (.bit Y z)))
  | ext (X Y) : Basic (.imp (.eqNum (.len X) (.len Y))
      (.imp (.eqNum (.fSE X Y) (.len X)) (.eqStr X Y)))


inductive Law : F Γ → Prop
  | logic {p} : Equality p → Law p
  | base {p} : Basic p → Law p
  | comp {Δ : List Sort2} (σ : Sub Δ Γ) (t : L2NumTerm Δ) (φ : F (.num :: Δ)) (z : N Γ) :
      Law (bi (.bit (.compStr t φ σ.tuple) z)
        (.and (strict z (σ.natT t.toLFP)) ((σ.pushN z).propT φ)))
  | upper {Δ : List Sort2} (σ : Sub Δ Γ) (t : L2NumTerm Δ) (φ : F (.num :: Δ)) :
      Law (.leNum (.minNum t φ σ.tuple) (σ.natT t.toLFP))
  | witness {Δ : List Sort2} (σ : Sub Δ Γ) (t : L2NumTerm Δ) (φ : F (.num :: Δ)) :
      Law (.imp (strict (.minNum t φ σ.tuple) (σ.natT t.toLFP))
        ((σ.pushN (.minNum t φ σ.tuple)).propT φ))
  | first {Δ : List Sort2} (σ : Sub Δ Γ) (t : L2NumTerm Δ) (φ : F (.num :: Δ)) (z : N Γ) :
      Law (.imp (strict z (.minNum t φ σ.tuple)) (.not ((σ.pushN z).propT φ)))
  | init {Δ : List Sort2} (σ : Sub Δ Γ) (G : S Δ) (H : S (.num :: .str :: Δ))
      (t : L2NumTerm (.num :: Δ)) :
      Law (.eqStr (.limRec G H t .zero σ.tuple) (σ.strT G))
  | step {Δ : List Sort2} (σ : Sub Δ Γ) (G : S Δ) (H : S (.num :: .str :: Δ))
      (t : L2NumTerm (.num :: Δ)) (k z : N Γ) :
      Law (bi (.bit (.limRec G H t (.add k .one) σ.tuple) z)
        (.and (strict z ((σ.pushN k).natT t.toLFP))
          (.bit (((σ.pushS (.limRec G H t k σ.tuple)).pushN k).strT H) z)))

def Provable (p : F Γ) := Derives Law p

end Ground

end Internal
end FeasibleLowerBounds
