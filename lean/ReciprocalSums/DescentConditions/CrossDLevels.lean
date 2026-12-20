import ReciprocalSums.DescentConditions.CrossDAnnulus
import ReciprocalSums.Diophantine.ModTwo

/-! Unramified discreteness from the lift itself.  Doubling forces an even
annular depth; the sample exponent rules out the middle radius. -/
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

structure Depth (m:C) (g:ℕ) : Prop where
  size : ‖Unram.U m‖=(1/2:ℝ)^g
  edge : ∀j:ℕ,g≠4*j

variable {g:ℕ}

theorem Depth.pos (h:Depth m g) : 0<‖Unram.U m‖ := by rw [h.size]; positivity

theorem Depth.small (h:Depth m g) : ‖Unram.U m‖≤1/2 := by
  have hz := h.edge 0
  rw [h.size]
  simpa only [pow_one] using
    pow_le_pow_of_le_one (by norm_num : (0:ℝ)≤1/2) (by norm_num) (show 1≤g by omega)

theorem Depth.mark (h:Depth m g) : Sat (Unram.U m) 0 := by
  apply Sat.zero.move
  rw [sub_zero]
  exact h.small

theorem Depth.nonzero (h:Depth m g) : m≠0 := by
  intro hx
  have hu:=h.small
  rw [hx,Unram.U,sub_zero,norm_div,norm_one,show (16:C)=4^2 by norm_num,norm_pow,nfour] at hu
  norm_num at hu

theorem Depth.not_one (h:Depth m g) : m≠1 := by
  intro hx
  have hu:=h.pos
  rw [hx,Unram.U,sub_self,zero_div,norm_zero] at hu
  exact lt_irrefl _ hu

variable {F:Type*} [Field F] [CharZero F] {κ:F→+*C} {f:F→+*F} {d:F}

theorem discrete (hf:Lift κ f) {z:F} (hp:0<‖κ z‖) (hs:‖κ z‖≤1) :
    ∃i:ℕ,‖κ z‖=(1/2:ℝ)^i := by
  obtain ⟨i,hl,hu⟩:=exists_nat_pow_near_of_lt_one hp hs
    (by norm_num : (0:ℝ)<1/2) (by norm_num)
  refine ⟨i,hu.eq_or_lt.resolve_right ?_⟩
  intro hlt
  have eq : ‖κ (z/(2:F)^i)‖=‖κ z‖/(1/2:ℝ)^i := by
    rw [map_div₀,map_pow,map_ofNat,norm_div,norm_pow,two_norm]
  have hsmall := hf.small (z/(2:F)^i) (by rw [eq,div_lt_one (by positivity)]; exact hlt)
  rw [eq,div_le_iff₀ (by positivity)] at hsmall
  rw [pow_succ'] at hl
  exact hl.not_ge hsmall

theorem Depth.even (h:Depth m g) (hf:Lift κ f)
    (hd:κ d=m) (P:Points d) (he:P∈doubled d) (hi:deep m (ReciprocalSums.Selmer.pointHom κ hd P)) :
    (∃i:Fin g,radius m (ReciprocalSums.Selmer.pointHom κ hd P)=(1/2:ℝ)^i.val) ∧
    radius m (ReciprocalSums.Selmer.pointHom κ hd P)^2≠‖Unram.U m‖ := by
  cases P with
  | zero => exact False.elim hi
  | some u v p =>
    change ‖Unram.U m‖ < ‖X (κ u)‖ ∧ ‖X (κ u)‖ < 1 at hi
    change (∃i:Fin g,‖X (κ u)‖=(1/2:ℝ)^i.val) ∧ ‖X (κ u)‖^2≠‖Unram.U m‖
    have hu : u≠1 := by
      intro h'
      have hh := hi.1
      rw [h',map_one,X,sub_self,zero_div,norm_zero] at hh
      exact (norm_nonneg _).not_gt hh
    have h₀ : d≠0 := fun h' => h.nonzero (by rw [← hd,h',map_zero])
    have h₁ : d≠1 := fun h' => h.not_one (by rw [← hd,h',map_one])
    have hsb:=((doubled_iff h₀ h₁ _).mp he).2
    have hs : IsSquare (u-1) := by simpa [pair,adjusted,sub_ne_zero.mpr hu] using hsb
    obtain ⟨z,hz⟩:=(isSquare_iff_exists_sq _).mp hs
    have hq : X (κ u)=(κ (z/2))^2 := by
      rw [X,← map_one κ,← map_sub,hz,map_pow,map_div₀,map_ofNat,div_pow]
      norm_num
    rw [hq,norm_pow (κ (z/2)) 2] at hi ⊢
    obtain ⟨i,heq⟩:=discrete hf (z:=z/2) (by
      nlinarith [norm_nonneg (κ (z/2)),h.pos,hi.1])
      (by nlinarith [hi.2])
    have hh := pow_right_strictAnti₀ (by norm_num : (0:ℝ)<1/2) (by norm_num)
    rw [heq,←pow_mul] at hi ⊢
    rw [h.size] at hi
    refine ⟨⟨⟨i*2,hh.lt_iff_gt.mp hi.1⟩,rfl⟩,?_⟩
    rw [h.size,←pow_mul]
    exact fun hh' => h.edge i (by have h' := hh.injective hh'; omega)

end ReciprocalSums.CrossDyad.Node
