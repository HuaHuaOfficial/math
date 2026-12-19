import ReciprocalSums.LevelStructures.CrossKUnfold
import ReciprocalSums.LevelStructures.CrossKActual
import ReciprocalSums.PrimeSelection.CrossPBit

/-! The two inputs are cochains for the *same geometric group* with
possibly different actions.  Local constancy is proved before taking
the pairing, and the twisting defect is an actual rational 2-torsion point. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Ω Quad Cuts ι resGal)
open G5.CTSk ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Tower ReciprocalSums.EllipticCurves.Tower.Binary ReciprocalSums.TameSymbols
open ReciprocalSums.WeilPairing.Descent Filter ReciprocalSums.CrossPrime.Govern
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 1200000

variable {α β:ℚ} (ha:α≠0) (hb:β≠0) (hab:α≠β)

def mixed (n:ℕ) (F L:Γ ℚ→Geom α β) : UnitPlane :=
  fun g j => pairing ha hb hab n (F g) (act (stable α β) g (L j))

def digit (a:Mark) (g:Γ ℚ) : Geom α β :=
  geomTor ha hb hab (a.1 g) (a.2 g)

theorem digit_two (a:Mark) (g:Γ ℚ) : (2:ℕ) • digit ha hb hab a g=0 := by
  rw [two_nsmul,digit,geomTor_double]

theorem digit_zero {a:Mark} {g:Γ ℚ} (h:code a g=0) : digit ha hb hab a g=0 := by
  have hl : bits a.1 g=0 := congrArg Prod.fst h
  have hr : bits a.2 g=0 := congrArg Prod.snd h
  simp [bits] at hl hr
  rw [digit,hl,hr,geomTor,tor11]

theorem digit_stable (a:Mark) (g j:Γ ℚ) :
    act (stable α β) g (digit ha hb hab a j) = digit ha hb hab a j :=
  geomTor_fixed ha hb hab g _ _

theorem cycle_loc {D:Center.System} (f:D.cycles) : Loc f.val := by
  intro g
  have hc : Tendsto (fun j:Γ ℚ => g⁻¹ * j) (𝓝 g) (𝓝 1) := by
    have h : Continuous (fun j:Γ ℚ => g⁻¹ * j) := by fun_prop
    simpa only [ContinuousAt,inv_mul_cancel] using h.continuousAt (x:=g)
  filter_upwards [hc.eventually f.property.2.1] with j hj
  have he := f.property.1 g (g⁻¹*j)
  rwa [mul_inv_cancel_left,hj,map_zero,zero_add] at he

theorem action_loc (P:Geom α β) : Loc (fun g:Γ ℚ=>act (stable α β) g P) := by
  intro g
  have hc : Tendsto (fun j:Γ ℚ => g⁻¹ * j) (𝓝 g) (𝓝 1) := by
    have h : Continuous (fun j:Γ ℚ => g⁻¹ * j) := by fun_prop
    simpa only [ContinuousAt,inv_mul_cancel] using h.continuousAt (x:=g)
  filter_upwards [hc.eventually (act_stabilizer (stable α β) P)] with j hj
  have he := act_mul (h:=stable α β) g (g⁻¹*j) P
  rwa [mul_inv_cancel_left,hj] at he

theorem mixed_loc (n:ℕ) {F L:Γ ℚ→Geom α β} (hf:Loc F) (hl:Loc L) :
    Loc (fun t:(Γ ℚ)×(Γ ℚ) => mixed ha hb hab n F L t.1 t.2) := by
  intro t
  filter_upwards [hf.pre continuous_fst t,hl.pre continuous_snd t,
    (action_loc (L t.2)).pre continuous_fst t] with p hp hq hr
  change F p.1=F t.1 at hp
  change L p.2=L t.2 at hq
  change act (stable α β) p.1 (L t.2)=act (stable α β) t.1 (L t.2) at hr
  unfold mixed
  rw [hp,hq,hr]

theorem act_scalar (g:Γ ℚ) (n:ℕ) (P:Geom α β) :
    n • act (stable α β) g P=act (stable α β) g (n • P) :=
  (map_nsmul (actHom (stable α β) g) n P).symm

theorem act_ann (g:Γ ℚ) {n:ℕ} {P:Geom α β} (h:n • P=0) :
    n • act (stable α β) g P=0 := by
  rw [act_scalar,h]
  exact map_zero (actHom (stable α β) g)

def drift (χ:Quad ℚ) (c:Mark) (g j:Γ ℚ) : Geom α β :=
  if χ g=1 then 0 else digit ha hb hab c j

theorem corrected_law {χ:Quad ℚ} {c:Mark} (F:((diagram α β).twist χ).cycles)
    (hf:∀g,(2:ℕ) • F.val g=digit ha hb hab c g) (g j:Γ ℚ) :
    let T : Γ ℚ → Geom α β := F.val
    T (g*j)=act (stable α β) g (T j)+T g+drift ha hb hab χ c g j := by
  intro T
  change ∀g,(2:ℕ) • T g=digit ha hb hab c g at hf
  have hl : T (g*j)=T g+(χ g:ℤ) • act (stable α β) g (T j) := actual_law F g j
  rw [hl,drift]
  rcases Int.units_eq_one_or (χ g) with he|he
  · rw [he,if_pos rfl,Units.val_one,one_zsmul,add_zero,add_comm]
  have hu : act (stable α β) g (T j) + act (stable α β) g (T j)=
      digit ha hb hab c j := by
    rw [←two_nsmul,act_scalar,hf,digit_stable]
  have hv := geomTor_double ha hb hab (c.1 j) (c.2 j)
  change digit ha hb hab c j + digit ha hb hab c j=0 at hv
  rw [he,if_neg (by decide : (-1:ℤˣ)≠1),Units.val_neg,Units.val_one,neg_one_zsmul]
  have hneg : -act (stable α β) g (T j)=
      act (stable α β) g (T j)+digit ha hb hab c j := by
    apply neg_eq_of_add_eq_zero_right
    rw [←add_assoc,hu,hv]
  rw [hneg]
  abel

end ReciprocalSums.CrossPrime.Triad
