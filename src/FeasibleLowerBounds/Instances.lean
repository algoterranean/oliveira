module
public import FeasibleLowerBounds.Henkin

/-! Ground axiom instances for equality, arithmetic, composition, guarded recursion and the two induction schemes. Induction witnesses are logical terms, without a running time requirement. -/

@[expose] public section

namespace FeasibleLowerBounds
namespace Internal
open Cslib.Logic Cslib.Logic.BoundedArithmetic Sort2

universe u
variable {Γ Δ Θ : List Sort2}


namespace Word
variable {m n k : ℕ}

namespace Bootstrap
set_option linter.unusedSectionVars false
variable {R : Type} [Zero R] [Add R] [Mul R] [LE R]
open Digits
open Digits.Recursion (statement polynomial circuit)

namespace Calculus

open Tree
local infix:50 " ≈₀ " => F.eq
local infix:50 " ⊑₀ " => F.le
local infixr:25 " ⟶₀ " => F.imp
local infix:65 " +₀ " => Tree.add
local infix:70 " *₀ " => Tree.mul
local notation "Z" => Tree.zero
local notation "U" => Tree.succ Tree.zero
local notation "D" => Tree.succ (Tree.succ Tree.zero)

/-- The witnesses are fixed for the predicate with its parameters, independently
of the challenged value. No congruence assumption for witness terms is needed. -/
inductive Law : F → Prop
  | refl (x : Tree) : Law (x ≈₀ x)
  | symm (x y : Tree) : Law (x ≈₀ y ⟶₀ y ≈₀ x)
  | trans (x y z : Tree) : Law (x ≈₀ y ⟶₀ y ≈₀ z ⟶₀ x ≈₀ z)
  | le (x y u v : Tree) : Law (x ≈₀ u ⟶₀ y ≈₀ v ⟶₀ x ⊑₀ y ⟶₀ u ⊑₀ v)
  | cs (x y : Tree) : Law (x ≈₀ y ⟶₀ succ x ≈₀ succ y)
  | cl (x y : Tree) : Law (x ≈₀ y ⟶₀ len x ≈₀ len y)
  | cadd (x y u v : Tree) : Law (x ≈₀ u ⟶₀ y ≈₀ v ⟶₀ add x y ≈₀ add u v)
  | cmul (x y u v : Tree) : Law (x ≈₀ u ⟶₀ y ≈₀ v ⟶₀ mul x y ≈₀ mul u v)
  | cshr (x y u v : Tree) : Law (x ≈₀ u ⟶₀ y ≈₀ v ⟶₀ shr x y ≈₀ shr u v)
  | csmash (x y u v : Tree) : Law (x ≈₀ u ⟶₀ y ≈₀ v ⟶₀ smash x y ≈₀ smash u v)
  | capp {n : ℕ} (a : T n) (v w : Vec Tree n) : Law (same v w ⟶₀ app a v ≈₀ app a w)
  | az (x : Tree) : Law (x +₀ Z ≈₀ x)
  | asucc (x y : Tree) : Law (x +₀ succ y ≈₀ succ (x +₀ y))
  | mz (x : Tree) : Law (x *₀ Z ≈₀ Z)
  | msucc (x y : Tree) : Law (x *₀ succ y ≈₀ x *₀ y +₀ x)
  | oz (x : Tree) : Law (Z ⊑₀ x)
  | osucc (x y : Tree) : Law (F.and
      (succ x ⊑₀ y ⟶₀ F.and (x ⊑₀ y) (.not (x ≈₀ y)))
      (F.and (x ⊑₀ y) (.not (x ≈₀ y)) ⟶₀ succ x ⊑₀ y))
  | first (x : Tree) : Law (shr x Z ≈₀ x)
  | digit (x i : Tree) : Law (F.or (shr x i ≈₀ D *₀ shr x (succ i))
      (shr x i ≈₀ succ (D *₀ shr x (succ i))))
  | empty : Law (len Z ≈₀ Z)
  | more (x : Tree) : Law (F.not (x ≈₀ Z) ⟶₀ len x ≈₀ succ (len (shr x U)))
  | unit : Law (smash Z U ≈₀ U)
  | double (x : Tree) : Law (F.not (x ≈₀ Z) ⟶₀ smash x U ≈₀ D *₀ smash (shr x U) U)
  | product (x y : Tree) : Law (F.not (y ≈₀ Z) ⟶₀
      smash x y ≈₀ smash x U *₀ smash x (shr y U))
  | arg {n : ℕ} (i : Fin n) (v : Vec Tree n) : Law (app (.arg i) v ≈₀ v i)
  | zero {n : ℕ} (v : Vec Tree n) : Law (app .zero v ≈₀ Z)
  | one {n : ℕ} (v : Vec Tree n) : Law (app .one v ≈₀ U)
  | add {n : ℕ} (a b : T n) (v : Vec Tree n) :
      Law (app (.add a b) v ≈₀ Tree.add (app a v) (app b v))
  | mul {n : ℕ} (a b : T n) (v : Vec Tree n) :
      Law (app (.mul a b) v ≈₀ Tree.mul (app a v) (app b v))
  | shr {n : ℕ} (a b : T n) (v : Vec Tree n) :
      Law (app (.shr a b) v ≈₀ Tree.shr (app a v) (app b v))
  | smash {n : ℕ} (a b : T n) (v : Vec Tree n) :
      Law (app (.smash a b) v ≈₀ Tree.smash (app a v) (app b v))
  | len {n : ℕ} (a : T n) (v : Vec Tree n) : Law (app (.len a) v ≈₀ Tree.len (app a v))
  | comp {m n : ℕ} (a : T m) (σ : Fin m → T n) (v : Vec Tree n) :
      Law (app (.comp a σ) v ≈₀ app a (fun i => app (σ i) v))
  | bound {n : ℕ} (g : T n) (h k : T (n+2)) (t : T (n+1)) (v : Vec Tree (n+1)) :
      Law (app (.limited g h k t) v ⊑₀ app t v)
  | start {n : ℕ} (g : T n) (h k : T (n+2)) (t : T (n+1)) (v : Vec Tree n) :
      Law (app g v ⊑₀ app t (push Z v) ⟶₀ app (.limited g h k t) (push Z v) ≈₀ app g v)
  | even {n : ℕ} (g : T n) (h k : T (n+2)) (t : T (n+1)) (y : Tree) (v : Vec Tree n) : Law (
      let f := app (.limited g h k t)
      let r := app h (push y (push (f (push y v)) v))
      (F.not (y ≈₀ Z) ⟶₀ r ⊑₀ app t (push (D *₀ y) v) ⟶₀ f (push (D *₀ y) v) ≈₀ r))
  | odd {n : ℕ} (g : T n) (h k : T (n+2)) (t : T (n+1)) (y : Tree) (v : Vec Tree n) : Law (
      let f := app (.limited g h k t)
      let r := app k (push y (push (f (push y v)) v))
      let z := succ (D *₀ y)
      (r ⊑₀ app t (push z v) ⟶₀ f (push z v) ≈₀ r))
  | ind (p : Condition) (x : Tree) : Law (
      let w := Tree.fail p
      (p.atWord Z ⟶₀ (p.atWord w ⟶₀ p.atWord (succ w)) ⟶₀ p.atWord x))
  | pind {n : ℕ} (e : Bool) (a b : T (n+1)) (v : Vec Tree n) (x : Tree) : Law (
      let w := Tree.gap e a b v
      let p := atom e a b v
      (p Z ⟶₀ (p (Tree.shr w U) ⟶₀ p w) ⟶₀ p x))

abbrev Provable (t : T 9) := Derives Law (app t input ≈₀ U)

end Calculus

end Bootstrap

end Word

end Internal
end FeasibleLowerBounds
