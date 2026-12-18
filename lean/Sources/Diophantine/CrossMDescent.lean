import DotsCrossPLanding
import DotsCrossKAction
import DotsKummerDescent

/-! Actions on the two-root cubic, including the trace and derivative for one inert orbit. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace DotsLift.CrossPrime.Triad
open AstraSelmer (Ω Γ ι Quad)
open G5.AstraTate G5.AstraShear DotsCurve.TateImage DotsCurve.Center Filter Finset
open scoped Classical Topology

variable {α β : ℚ} {χ : Quad ℚ} {U : Axes (Geom α β)} {τ : Γ ℚ}
    {P Q A B : Geom α β} {n : ℕ} {g h : cutGroup χ}

@[simp] theorem move_one (P : Geom α β) : move α β (1:cutGroup χ) P=P := by
  cases P <;> rfl

theorem move_mul (g h : cutGroup χ) (P : Geom α β) :
    move α β (g*h) P=move α β g (move α β h P) :=
  G5.CTSk.act_mul (h:=stable α β) g.val h.val P

def AbelianAt (χ : Quad ℚ) (P : Geom α β) : Prop :=
  ∀ a ∈ (commutator (cutGroup χ)).topologicalClosure, move α β a P=P

theorem abelian_zero (χ : Quad ℚ) : AbelianAt χ (0:Geom α β) := fun _ _ => map_zero _

theorem AbelianAt.add (hp : AbelianAt χ P) (hq : AbelianAt χ Q) : AbelianAt χ (P+Q) :=
  fun a ha => by rw [map_add,hp a ha,hq a ha]

theorem AbelianAt.sub (hp : AbelianAt χ P) (hq : AbelianAt χ Q) : AbelianAt χ (P-Q) :=
  fun a ha => by rw [map_sub,hp a ha,hq a ha]

theorem AbelianAt.nsmul (hp : AbelianAt χ P) (r : ℕ) : AbelianAt χ (r • P) :=
  fun a ha => by rw [map_nsmul,hp a ha]

theorem AbelianAt.zsmul (hp : AbelianAt χ P) (r : ℤ) : AbelianAt χ (r • P) :=
  fun a ha => by rw [map_zsmul,hp a ha]

theorem AbelianAt.transport (hp : AbelianAt χ P) (g : cutGroup χ) :
    AbelianAt χ (move α β g P) := by
  intro a ha
  let N := (commutator (cutGroup χ)).topologicalClosure
  have : N.Normal := Subgroup.is_normal_topologicalClosure _
  have hn : g⁻¹*a*g ∈ N := by simpa using Subgroup.Normal.conj_mem (H:=N) a ha g⁻¹
  rw [←move_mul,show a*g=g*(g⁻¹*a*g) by group,move_mul,hp _ hn]

theorem abelian_of_character {G : Type*} [CommMonoid G] [TopologicalSpace G] [T1Space G]
    (θ : cutGroup χ →* G) (hc : Continuous θ)
    (hf : ∀ a ∈ θ.ker, move α β a P=P) : AbelianAt χ P := by
  have hk : (commutator (cutGroup χ)).topologicalClosure ≤ θ.ker :=
    (commutator (cutGroup χ)).topologicalClosure_minimal (comm_trivial θ)
      (isClosed_singleton.preimage hc)
  exact fun a ha => hf a (hk ha)

def Corrects (P : Geom α β) (n : ℕ) (g : cutGroup χ) (A : Geom α β) : Prop :=
  AbelianAt χ A ∧ (2^n:ℕ) • A=move α β g P-P

theorem corrects_of_fixed (hf : move α β g P=P) (n : ℕ) : Corrects P n g 0 :=
  ⟨abelian_zero χ,by rw [smul_zero,hf,sub_self]⟩

theorem Corrects.mul (hg : Corrects P n g A) (hh : Corrects P n h B) :
    Corrects P n (g*h) (move α β g B+A) := by
  refine ⟨(hh.1.transport g).add hg.1,?_⟩
  rw [smul_add,←map_nsmul,hh.2,hg.2,map_sub,move_mul]
  abel

variable {L : Subgroup (cutGroup χ)}

structure Descent (P Q : Geom α β) (n : ℕ) (L : Subgroup (cutGroup χ))
    (z : L → Geom α β) : Prop where
  division : (2^n:ℕ) • Q=P
  torsion : ∀ a, (2^n:ℕ) • z a=0
  crossed : ∀ a b, z (a*b)=move α β a.val (z b)+z a
  continuous : IsLocallyConstant z
  formula : ∀ a A, Corrects P n a.val A →
    z a=(4:ℕ) • (move α β a.val Q-Q-A)

theorem Descent.upstairs {z : L → Geom α β} (h : Descent P Q n L z)
    {a : L} (ha : move α β a.val P=P) :
    z a=move α β a.val ((4:ℕ) • Q)-(4:ℕ) • Q := by
  rw [h.formula a 0 (corrects_of_fixed ha _),sub_zero,smul_sub,map_nsmul]

variable {X Y : Geom α β}

def diffPoint (g : cutGroup χ) (r : ℕ) (Y : Geom α β) : Geom α β :=
  ∑ j ∈ range r, j • move α β (g^j) Y

theorem AbelianAt.derivative (h : AbelianAt χ Y) (g : cutGroup χ) (r : ℕ) :
    AbelianAt χ (diffPoint g r Y) := by
  intro a ha
  rw [diffPoint,map_sum]
  apply sum_congr rfl
  intro j _
  exact ((h.transport (g^j)).nsmul j) a ha

theorem norm_diff {r : ℕ} (hp : move α β (g^r) Y=Y) :
    move α β g (diffPoint g r Y)-diffPoint g r Y =
      r • Y-orbitTrace g r Y := by
  have h := DotsCurve.Derivative.discrete_diff (fun j => move α β (g^j) Y) (r:=r) (by simpa using hp)
  simp only [diffPoint,orbitTrace,map_sum,map_nsmul,←move_mul,←pow_succ']
  simpa only [pow_zero,move_one] using h

theorem point_correction {r a : ℤ} {t : ℕ}
    (hX : AbelianAt χ X) (hY : AbelianAt χ Y)
    (hperiod : move α β (g^t) Y=Y) (htrace : orbitTrace g t Y=a • X)
    (hr : (t:ℤ)=2^n*r) {s : ℤ} (hs : a=2^n*s) :
    Corrects (diffPoint g t Y) n g (r • Y-s • X) := by
  refine ⟨(hY.zsmul r).sub (hX.zsmul s),?_⟩
  rw [norm_diff hperiod,htrace,←Nat.cast_smul_eq_nsmul ℤ,←Nat.cast_smul_eq_nsmul ℤ t,
    Nat.cast_pow,Nat.cast_ofNat,hr,hs,smul_sub,mul_smul,mul_smul]

end DotsLift.CrossPrime.Triad

#print axioms DotsLift.CrossPrime.Triad.AbelianAt
#print axioms DotsLift.CrossPrime.Triad.AbelianAt.transport
#print axioms DotsLift.CrossPrime.Triad.Descent.upstairs
#print axioms DotsLift.CrossPrime.Triad.norm_diff
#print axioms DotsLift.CrossPrime.Triad.point_correction
