import DotsCTAnchor
import DotsLayer

/-! # Fixed-width central rows, before any claim of duality

Index e is the precision and i the auxiliary-prime index.  In a row
at precision e every value, uniformly in sigma and j, belongs to E[2^e].
The varying exponent v(i,sigma) is not replaced by zero.  Index j runs
in the actual wave convention: applying U removes the j=0 coordinate.
-/
set_option autoImplicit false
set_option maxHeartbeats 1800000
noncomputable section
namespace DotsCT.Bank
open DotsCurve AstraSelmer Filter
open scoped Classical
local notation "O" => ℤ_[2]
local notation "k" => ℚ_[2]

variable {A:Type} [AddCommGroup A] {K:Type} [Field K] {m:K}
    {e n b:ℕ} {V:Filter ℕ} {v:ℕ→Γ K→ℕ}

abbrev Cap (A:Type) [AddCommGroup A] (e:ℕ) := ↥(layer A e)

theorem stop (x:Cap A e) : (2:ℕ)^e • x=0 := Subtype.ext x.property

scoped instance capModule (A:Type) [AddCommGroup A] (e:ℕ) : Module O (Cap A e) :=
  letI : Module (ZMod (2^e)) (Cap A e):=AddCommGroup.zmodModule stop
  Module.compHom (Cap A e) (PadicInt.toZModPow e)

theorem act_cap (x:Cap A e) (u:O) : u • x=(PadicInt.toZModPow e u).val • x := by
  letI : Module (ZMod (2^e)) (Cap A e):=AddCommGroup.zmodModule stop
  rw [←Nat.cast_smul_eq_nsmul (R:=ZMod (2^e)),ZMod.natCast_zmod_val]
  rfl

theorem act_cap_of_le {b:ℕ} (x:Cap A e) (u:O) (hb:e≤b) :
    u • x=(PadicInt.toZModPow b u).val • x := by
  letI : Module (ZMod (2^e)) (Cap A e):=AddCommGroup.zmodModule stop
  have he : ((PadicInt.toZModPow b u).val:ZMod (2^e))=PadicInt.toZModPow e u :=
    (ZMod.cast_eq_val _).symm.trans (PadicInt.cast_toZModPow (p:=2) e b hb u)
  rw [←Nat.cast_smul_eq_nsmul (R:=ZMod (2^e)),he]
  rfl

abbrev Row (m:K) := Γ K→ℕ→Geom m
abbrev Raw (m:K) := ∀e:ℕ,Cap (ℕ→Row m) e

theorem value (x:Raw m) (e i:ℕ) (σ:Γ K) (j:ℕ) :
    (2:ℕ)^e • (x e).val i σ j=0 :=
  congrFun (congrFun (congrFun
    (show (2:ℕ)^e • (x e).val=0 from (x e).property) i) σ) j

def move (m:K) (b:ℕ) : Row m →+ Row m where
  toFun x σ j:=x σ (j+b)
  map_zero':=rfl
  map_add' _ _:=rfl

def step (m:K) (b:ℕ) : Module.End O (Raw m) where
  toFun x e := ⟨fun i=>move m b ((x e).val i),by
    change (2:ℕ)^e • (fun i=>move m b ((x e).val i))=0
    funext i σ j
    exact value x e i σ (j+b)⟩
  map_add' _ _:=rfl
  map_smul' u x:=by
    funext e
    apply Subtype.ext
    funext i σ j
    change (u • x e).val i σ (j+b)=(u • (⟨fun i=>move m b ((x e).val i),
      show (2:ℕ)^e • (fun i=>move m b ((x e).val i))=0 from
        funext fun i=>funext fun σ=>funext fun j=>value x e i σ (j+b)⟩:Cap (ℕ→Row m) e)).val i σ j
    rw [act_cap,act_cap]
    rfl

theorem step_val (x:Raw m) (b e i:ℕ) (σ:Γ K) (j:ℕ) :
    (step m b x e).val i σ j=(x e).val i σ (j+b) := rfl

def coherent (m:K) (V:Filter ℕ) : Submodule O (Raw m) where
  carrier:={x|∀e:ℕ,∀ᶠ i in V, (2:ℕ) • (x (e+1)).val i=(x e).val i}
  zero_mem':=by intro e;exact Eventually.of_forall fun i=>smul_zero _
  add_mem':=by
    intro x y hx hy e
    filter_upwards [hx e,hy e] with i hi hj
    exact (smul_add (2:ℕ) ((x (e+1)).val i) ((y (e+1)).val i)).trans (congrArg₂ (·+·) hi hj)
  smul_mem':=by
    intro u x hx e
    filter_upwards [hx e] with i hi
    change (2:ℕ) • (u • x (e+1)).val i=(u • x e).val i
    rw [act_cap,act_cap_of_le _ _ (Nat.le_succ e)]
    change (2:ℕ) • ((PadicInt.toZModPow (e+1) u).val • (x (e+1)).val i)=
      (PadicInt.toZModPow (e+1) u).val • (x e).val i
    rw [smul_comm,hi]

def every (m:K) (V:Filter ℕ)
    (P:ℕ→ℕ→AddSubgroup (Row m)) : Submodule O (Raw m) where
  carrier:={x|∀e:ℕ,∀ᶠ i in V, (x e).val i∈P e i}
  zero_mem':=by intro e; exact Eventually.of_forall fun i=>(P e i).zero_mem
  add_mem':=by
    intro x y hx hy e
    filter_upwards [hx e,hy e] with i hi hj
    exact (P e i).add_mem hi hj
  smul_mem':=by
    intro u x hx e
    filter_upwards [hx e] with i hi
    change (u • x e).val i∈P e i
    rw [act_cap]
    exact (P e i).nsmul_mem hi _

def lane (m:K) (n:ℕ) : AddSubgroup (Row m) where
  carrier:={x|∀σ j,n≤j→x σ j=0}
  zero_mem':=fun _ _ _=>rfl
  add_mem':=by
    intro x y hx hy σ j h
    exact (congrArg₂ (·+·) (hx σ j h) (hy σ j h)).trans (zero_add _)
  neg_mem':=by
    intro x hx σ j h
    exact (congrArg Neg.neg (hx σ j h)).trans neg_zero

def short (m:K) (V:Filter ℕ) (n:ℕ) : Submodule O (Raw m) :=
  every m V fun _ _=>lane m n

theorem short_zero {x:Raw m} : x∈short m V 0 ↔ ∀e:ℕ,∀ᶠ i in V, (x e).val i=0 := by
  constructor
  · intro h e
    exact (h e).mono fun i hi=>funext fun σ=>funext fun j=>hi σ j (Nat.zero_le j)
  intro h e
  exact (h e).mono fun i hi σ j _=>congrFun (congrFun hi σ) j

theorem short_shift {x:Raw m} (hx:x∈short m V (n+b)) : step m b x∈short m V n := by
  intro e
  filter_upwards [hx e] with i hi
  intro σ j hj
  exact hi σ (j+b) (Nat.add_le_add_right hj b)

theorem coherent_shift {x:Raw m} (hx:x∈coherent m V) : step m b x∈coherent m V := by
  intro e
  filter_upwards [hx e] with i hi
  funext σ j
  exact congrFun (congrFun hi σ) (j+b)

#print axioms act_cap
#print axioms act_cap_of_le
#print axioms step_val
#print axioms short_zero
#print axioms short_shift
#print axioms coherent_shift
end DotsCT.Bank
end
