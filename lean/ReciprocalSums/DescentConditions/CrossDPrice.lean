import ReciprocalSums.DescentConditions.CrossDLevels
import ReciprocalSums.DescentConditions.CrossDPair
import Mathlib.Data.Fintype.Pigeonhole

/-! A single odd multiplier for all unramified fields, not a bound
depending on the residue degree or the order of the point. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 490000
namespace ReciprocalSums.CrossDyad.Node
open ReciprocalSums.DescentCohomology.LocalTwo ReciprocalSums.DescentCohomology.LocalTwo.Unram
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center.Receiver
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.Tate ReciprocalSums.EllipticCurves.Center.Receiver.CM.QSeries.Sheet.Dyadic
open IsUltrametricDist WeierstrassCurve
open scoped Classical
local notation "C" => ℂ_[2]
variable {m x y t z r w:C}

def price : ℕ → ℕ
  | 0 => 1
  | j+1 => price j * ((2^(j+1)+1)*(2^(j+1)-1))

theorem price_odd (j:ℕ) : Odd (price j) := by
  induction j with
  | zero => exact odd_one
  | succ j ih =>
    rw [price,pow_succ]
    have h : 0 < (2:ℕ)^j := by positivity
    exact ih.mul (Odd.mul ⟨2^j,by omega⟩ ⟨2^j-1,by omega⟩)

theorem price_dvd {i j:ℕ} (h:0 < i) (h':i≤j) :
    2^i+1 ∣ price j ∧ 2^i-1 ∣ price j := by
  induction j with
  | zero => omega
  | succ j ih =>
    rw [price]
    rcases lt_or_eq_of_le h' with hj|hj
    · have hh := ih (by omega)
      exact ⟨dvd_mul_of_dvd_left hh.1 _,dvd_mul_of_dvd_left hh.2 _⟩
    subst i
    exact ⟨dvd_mul_of_dvd_right (dvd_mul_right _ _) _,
      dvd_mul_of_dvd_right (dvd_mul_left _ _) _⟩

variable {g:ℕ} {F:Type*} [Field F] [CharZero F] {κ:F→+*C} {f:F→+*F} {d:F}

theorem Depth.reach (hm:Depth m g) (hf:Lift κ f) (hd:κ d=m) (P:Points d) :
    ∃ k : ℕ, k ∣ price g ∧ high m (ReciprocalSums.Selmer.pointHom κ hd ((4:ℕ) • (k • P))) := by
  by_contra h0
  have hi (k:ℕ) (hk:k ∣ price g) (i:ℕ) :
      deep m (ReciprocalSums.Selmer.pointHom κ hd ((2:ℕ)^(i+1) • (k • P))) := by
    induction i with
    | zero =>
      by_contra he
      apply h0
      refine ⟨k,hk,?_⟩
      rw [show (4:ℕ)=2*2 by decide,mul_smul,two_smul,map_add]
      rw [pow_one] at he
      exact out_double hm.pos (hm.small.trans_lt (by norm_num)) _ he
    | succ i ih =>
      have hh : (2:ℕ)^(i+1) • (k • P) ∈ doubled d := by
        rw [pow_succ',mul_smul,two_smul]
        exact (mem_doubled _).mpr ⟨_,rfl⟩
      rw [pow_succ' 2 (i+1),mul_smul,two_smul,map_add]
      exact deep_double _ ih (hm.even hf hd _ hh ih).2
  let Z (i:ℕ) := (2:ℕ)^(i+1) • P
  have hz (i:ℕ) : deep m (ReciprocalSums.Selmer.pointHom κ hd (Z i)) := by
    simpa only [one_smul] using hi 1 (one_dvd _) i
  have ht (i:ℕ) : Z i∈doubled d := by
    unfold Z
    rw [pow_succ',mul_smul,two_smul]
    exact (mem_doubled _).mpr ⟨_,rfl⟩
  have hab (i:Fin (g+1)) := (hm.even hf hd _ (ht i) (hz i)).1
  choose H hH using hab
  obtain ⟨i,j,hij,he⟩ := Fintype.exists_ne_map_eq_of_card_lt H (by simp)
  have hpair : ∃ i j : ℕ, i < j ∧ j ≤ g ∧
      radius m (ReciprocalSums.Selmer.pointHom κ hd (Z j))=radius m (ReciprocalSums.Selmer.pointHom κ hd (Z i)) := by
    rcases hij.lt_or_gt with h|h
    · exact ⟨i,j,h,Nat.le_of_lt_succ j.isLt,by rw [hH i,hH j,he]⟩
    exact ⟨j,i,h,Nat.le_of_lt_succ i.isLt,by rw [hH j,hH i,he]⟩
  obtain ⟨i,j,hij,hjg,he⟩ := hpair
  let a := (2:ℕ)^(j-i)
  have ha : 0 < a := by unfold a; positivity
  obtain ⟨hp,hn⟩ := price_dvd (show 0<j-i by omega) (show j-i≤g by omega)
  have hD : Z j = a • Z i := by
    unfold Z a
    rw [←mul_smul,←pow_add,show j-i+(i+1)=j+1 by omega]
  apply collide _ _ (hz j) (hz i) he
  · rw [←map_add,hD,←succ_nsmul,show (a+1) • Z i=(2:ℕ)^(i+1) • ((a+1) • P) from smul_comm _ _ _]
    exact hi _ hp i
  have heq : a • Z i-Z i=(a-1) • Z i := by
    rw [sub_eq_iff_eq_add,←succ_nsmul,Nat.sub_add_cancel ha]
  rw [←map_sub,hD,heq,show (a-1) • Z i=(2:ℕ)^(i+1) • ((a-1) • P) from smul_comm _ _ _]
  exact hi _ hn i

end ReciprocalSums.CrossDyad.Node
