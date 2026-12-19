import ReciprocalSums.DescentConditions.CrossDWeave
import ReciprocalSums.Descent.LocalAugment

/-! A genuine small-domain row.  The predicate in the original CT
previous module was conditional on a good-reduction Sample.  It must not be
used vacuously for split multiplicative reduction. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology ReciprocalSums.DescentCohomology.Bank ReciprocalSums.DescentCohomology.Bank.FiniteRow
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram ReciprocalSums.DescentCohomology.LocalTwo.Unram.Generator
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver Tube ReciprocalSums.Selmer ReciprocalSums.Frobenius
open scoped Classical
local notation "C" => ℂ_[2]
local notation "k" => ℚ_[2]
local notation "G" => Γ ℚ_[2]

open Finset
variable {m:ℚ} {h n e b:ℕ} {t:G→ℕ}

def node_paid (m:ℚ) (t:G→ℕ) (h e:ℕ) : AddSubgroup (Index h→Geom (m:k)) where
  carrier:={d| (∀σ i,(2:ℕ)^e • FiniteRow.charge (m:k) t h σ d i=0) ∧
    ∀{J:ℕ},Depth (m:C) J→∀i,thin m ((2:ℕ)^e • d i)}
  zero_mem':=by
    constructor
    · intro σ i
      rw [map_zero,Pi.zero_apply,smul_zero]
    intro _ _ i
    rw [Pi.zero_apply,smul_zero]
    unfold thin
    rw [map_zero]
    exact Tube.zero_in (by norm_num)
  add_mem':=by
    rintro u v ⟨hu,hp⟩ ⟨hv,hq⟩
    constructor
    · intro σ i
      rw [map_add,Pi.add_apply,smul_add,hu,hv,add_zero]
    intro _ s i
    unfold thin
    rw [Pi.add_apply,smul_add,map_add]
    exact (Tube.sum (node_sample_bound s.mark) (by norm_num) (hp s i) (hq s i)).1
  neg_mem':=by
    rintro u ⟨hu,hp⟩
    constructor
    · intro σ i
      rw [map_neg,Pi.neg_apply,smul_neg,hu,neg_zero]
    intro _ s i
    unfold thin
    rw [Pi.neg_apply,smul_neg,map_neg]
    exact Tube.neg (by norm_num) (hp s i)

def Core (m:ℚ) (t:G→ℕ) (h n e:ℕ) : AddSubgroup (Row (m:k)):=
  (node_paid m t h e).map (paint (m:k) t h n)

theorem Core.tail {y:Row (m:k)} (hy:y∈Core m t h n e) : y∈lane (m:k) n:=by
  obtain ⟨d,_,rfl⟩:=hy
  exact fun σ j hj=>read_limit (FiniteRow.charge (m:k) t h σ d) hj

theorem Core.kill {y:Row (m:k)} (hy:y∈Core m t h n e) : (2:ℕ)^e • y=0:=by
  obtain ⟨d,hd,rfl⟩:=hy
  funext σ
  change (2:ℕ)^e • read n (FiniteRow.charge (m:k) t h σ d)=0
  have H:(2:ℕ)^e • FiniteRow.charge (m:k) t h σ d=0:=funext (hd.1 σ)
  rw [←map_nsmul,H,map_zero]

theorem Core.wall (m:ℚ) (t:G→ℕ) (hh:e+n≤h) :
    Walls (m:k) t n e≤Core m t h n e:=by
  intro y hy
  obtain ⟨d,hd,he⟩:=lift_wall hh hy
  refine ⟨d,⟨?_,?_⟩,he⟩
  · intro σ i
    rw [←Pi.smul_apply,←map_nsmul,show (2:ℕ)^e • d=0 from funext hd,map_zero]
    rfl
  intro _ s i
  rw [hd]
  unfold thin
  rw [map_zero]
  exact Tube.zero_in (by norm_num)

theorem Core.rise (m:ℚ) (t:G→ℕ) (hh:e+(n+1)≤h) :
    Core m t h n e≤Core m t h (n+1) e:=by
  rintro _ ⟨d,hd,rfl⟩
  refine ⟨FiniteRow.diff d,⟨?_,?_⟩,paint_diff hh hd.1⟩
  · intro σ i
    rw [charge_diff]
    let v:=FiniteRow.charge (m:k) t h σ d
    change (2:ℕ)^e • (v (i-1)-v i)=0
    rw [smul_sub,show (2:ℕ)^e • v (i-1)=0 from hd.1 σ _,show (2:ℕ)^e • v i=0 from hd.1 σ _,sub_zero]
  intro _ s i
  change thin m ((2:ℕ)^e • (d (i-1)-d i))
  unfold thin
  rw [smul_sub,map_sub]
  exact node_diff_small s (hd.2 s _) (hd.2 s _)

theorem Core.mono (m:ℚ) (t:G→ℕ) (hj:n≤b) (hh:e+b≤h) :
    Core m t h n e≤Core m t h b e:=by
  induction b, hj using Nat.le_induction with
  | base =>exact le_rfl
  | succ b hj ih =>exact (ih (by omega)).trans (Core.rise m t hh)

theorem Core.shift {y:Row (m:k)} (hy:y∈Core m t h (n+b) e) :
    move (m:k) b y∈Core m t h n e:=by
  obtain ⟨d,hd,rfl⟩:=hy
  exact ⟨d,hd,(paint_shift t n b d).symm⟩

theorem Core.step {y:Row (m:k)} (hy:y∈Core m t h n e) (hh:e+n≤h) (b:ℕ) :
    move (m:k) b y∈Core m t h n e:=by
  by_cases hb:b≤n
  · obtain ⟨a,rfl⟩:=Nat.exists_eq_add_of_le' hb
    exact Core.mono m t (show a≤a+b by omega) hh (Core.shift hy)
  rw [show move (m:k) b y=0 from funext fun σ=>funext fun j=>Core.tail hy σ _ (by omega)]
  exact AddSubgroup.zero_mem _


theorem price_bezout (J e:ℕ) : ∃ a b:ℕ, a * price J = 1 + b * 2^e := by
  obtain ⟨w,hw⟩:=price_odd J
  induction e with
  | zero => exact ⟨1,2*w,by rw [hw];ring⟩
  | succ e ih =>
    obtain ⟨a,b,ha⟩:=ih
    rcases Nat.even_or_odd b with ⟨c,rfl⟩|⟨c,rfl⟩
    · exact ⟨a,c,by rw [ha,pow_succ];ring⟩
    exact ⟨a+2^e,c+w+1,by rw [add_mul,ha,pow_succ,hw];ring⟩

theorem price_remove {A:Type*} [AddCommGroup A] {J a b:ℕ}
    (ha:a * price J = 1 + b * 2^e) {x:A} (hx:(2:ℕ)^e • x=0) :
    a • (((16:ℕ)*price J) • x) = (16:ℕ) • x := by
  rw [mul_comm (16:ℕ),mul_smul,←mul_smul a,ha,add_smul,one_smul,mul_smul,
    smul_comm ((2:ℕ)^e) (16:ℕ),hx,smul_zero,smul_zero,add_zero]

end ReciprocalSums.CrossDyad.Node
