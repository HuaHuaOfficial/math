import ReciprocalSums.Descent.SplitPrimes.Gauss
import ReciprocalSums.Descent.SplitPrimes.Limit

/-! Joint autocorrelations on a finite abelian group, not just
a cyclic quotient. The same quadratic cut and the same dyadic embedding
as for the one-dimensional calibrated logarithm. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Filter ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative IntermediateField
open Tate Return Return.Landing
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology
local notation "K₂" => ℂ_[2]

variable {J B:Type} [Fintype J] [AddCommGroup B] {p:ℕ} {χ:Quad ℚ}
    {m δ:ℚ} {ρ:AA→+*K₂} {Y:J→Geom m} {i:J→B}

def Slide (i:J→B) (Y:J→Geom m) (g:cutGroup χ) (s:B) : Prop :=
  ∃τ:Equiv.Perm J,∀j,i (τ j)=i j+s ∧ move m g (Y j)=Y (τ j)

def covary {R:Type} [CommRing R] (i:J→B) (Y:J→R) (t:B) : R :=
  ∑ j, ∑ k, if i j-i k=t then Y j * Y k else 0

theorem covary_map {R S:Type} [CommRing R] [CommRing S]
    (i:J→B) (Y:J→R) (t:B) (f:R→+*S) :
    f (covary i Y t)=covary i (f ∘ Y) t := by
  simp only [covary,map_sum,apply_ite,map_mul,map_zero,Function.comp_apply]

theorem covary_rename {R:Type} [CommRing R] {u:B} (Y:J→R) (t:B)
    (σ:Equiv.Perm J) (hσ:∀j,i (σ j)=i j+u) :
    covary i (Y ∘ σ) t=covary i Y t := by
  unfold covary
  conv_rhs =>
    rw [← Equiv.sum_comp σ]
    arg 2
    ext j
    rw [← Equiv.sum_comp σ]
  simp only [hσ,add_sub_add_right_eq_sub,Function.comp_apply]

theorem covary_cut (h:∀g:cutGroup χ,∃s,Slide i Y g s) (k:ℕ) (δ:ℚ) (t:B) :
    covary i (Ray.fraction k δ ∘ Y) t ∈ cutField χ := by
  apply (mem_fixedField_iff _ _).mpr
  intro g hg
  let γ:cutGroup χ := ⟨g,hg⟩
  obtain ⟨s,σ,hσ⟩ := h γ
  change g.toRingHom (covary i (Ray.fraction k δ ∘ Y) t)=_
  rw [covary_map]
  have he : g.toRingHom ∘ (Ray.fraction k δ ∘ Y) = (Ray.fraction k δ ∘ Y) ∘ σ := by
    funext j
    exact (Ray.fraction_move (Y j) k δ γ).trans (congrArg _ (hσ j).2)
  rw [he]
  exact covary_rename _ _ σ (u:=s) (fun j=>(hσ j).1)

theorem covary_rational (h:∀g:cutGroup χ,∃s,Slide i Y g s)
    (hd:Cuts (-(p:ℚ)) χ) (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    {δ:ℚ} {G:Geom m→K₂}
    (ht:∀j,Tendsto (fun k:ℕ=>ρ (Ray.fraction k δ (Y j))) atTop (𝓝 (G (Y j))))
    (t:B) :
    ∃q:ℚ_[2],algebraMap ℚ_[2] K₂ q=covary i (G ∘ Y) t := by
  have hl : Tendsto (fun k:ℕ=>ρ (covary i (Ray.fraction k δ ∘ Y) t)) atTop
      (𝓝 (covary i (G ∘ Y) t)) := by
    simp only [covary,Function.comp_apply,map_sum,apply_ite,map_zero,map_mul]
    refine tendsto_finsetSum _ (fun j _=>tendsto_finsetSum _ (fun l _=>?_))
    by_cases he : i j-i l=t
    · simp only [ite_eq_left he]
      exact (ht j).mul (ht l)
    simp only [ite_eq_right he]
    exact tendsto_const_nhds
  exact Ray.dyadic_closed.mem_of_tendsto hl
    (Eventually.of_forall fun k=>Ray.cut_dyadic hd hs (covary_cut h k δ t))

theorem integral_covary {i:J→B} {Y:J→Geom m} {G:Geom m→+K₂}
    (hc:Ray.Calibrated ρ δ G) (h:∀g:cutGroup χ,∃s,Slide i Y g s)
    (hd:Cuts (-(p:ℚ)) χ) (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    (hb:∀j, ‖Tube.tag ρ (δ:K₂) (Y j)‖≤1) (t:B) :
    ∃q:ℤ_[2],algebraMap ℚ_[2] K₂ (q:ℚ_[2])=covary i (G ∘ Y) t := by
  obtain ⟨q,hq⟩ := covary_rational (ρ:=ρ) (δ:=δ) (G:=G) h hd hs (fun j=>(hc _ (hb j)).1) t
  have hl : ‖q‖≤1 := by
    have hn : ‖algebraMap ℚ_[2] K₂ q‖=‖q‖ := PadicComplex.norm_extends' 2 q
    rw [←hn,hq,covary]
    refine Ray.unit_sum _ (fun j=>Ray.unit_sum _ (fun k=>?_) _) _
    split_ifs
    · exact Tube.mul_unit (hc.bounded (hb j)) (hc.bounded (hb k))
    simp
  exact ⟨⟨q,hl⟩,hq⟩


variable {F:Type} [Field F] [Fintype B]
theorem covary_spectrum (i:J→B) (Y:J→F) (η:AddChar (B) F) :
    (∑t,η t * covary i Y t)=(∑j,η (i j)*Y j)*(∑k,η⁻¹ (i k)*Y k) := by
  unfold covary
  conv_lhs => simp only [Finset.mul_sum]
  rw [Finset.sum_comm,Finset.sum_mul]
  refine Finset.sum_congr rfl (fun j _=>?_)
  rw [Finset.sum_comm,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun k _=>?_)
  simp only [mul_ite,mul_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true,
    sub_eq_add_neg,AddChar.map_add_eq_mul,AddChar.inv_apply]
  ring


end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end

/-! Both real geometric expressions use the signed
actual table, including its opposite two-adic mark at the center.
No coefficient cut is assumed for a single logarithm. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Filter ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative IntermediateField
open Tate Return Return.Landing
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology
local notation "K₂" => ℂ_[2]

variable {F J B C:Type} [Field F] [Fintype J] [AddCommGroup B] [AddCommGroup C]

def duplex (θ:AddChar B F) (η:AddChar C F) : AddChar (B×C) F where
  toFun x:=θ x.1 * η x.2
  map_zero_eq_one':=by simp only [Prod.fst_zero,Prod.snd_zero,AddChar.map_zero_eq_one,mul_one]
  map_add_eq_mul':=fun x y=>by
    simp only [Prod.fst_add,Prod.snd_add,AddChar.map_add_eq_mul]
    ring

theorem duplex_inv (θ:AddChar B F) (η:AddChar C F) :
    (duplex θ η)⁻¹ = duplex θ⁻¹ η⁻¹:=by
  ext x
  simp only [AddChar.inv_apply]
  rfl

def transform (i:J→B) (Y:J→F) (θ:AddChar B F) : F:=∑j,θ (i j)*Y j

theorem transform_pair {m δ:ℚ} {p:ℕ} {χ:Quad ℚ} {ρ:AA→+*K₂}
    {i:J→B} {Y:J→Geom m} {G:Geom m→+K₂} [Fintype B]
    (hc:Ray.Calibrated ρ δ G) (h:∀g:cutGroup χ,∃s,Slide i Y g s)
    (hd:Cuts (-(p:ℚ)) χ) (hs:IsSquare (algebraMap ℚ ℚ_[2] (-(p:ℚ))))
    (hb:∀j, ‖Tube.tag ρ (δ:K₂) (Y j)‖≤1) :
    ∃ v:B→ℤ_[2],∀θ:AddChar B K₂, transform i (G ∘ Y) θ * transform i (G ∘ Y) θ⁻¹ =
      ∑t, θ t*incl (v t):=by
  choose v hv using integral_covary hc h hd hs hb
  refine ⟨v,fun θ=>?_⟩
  rw [transform,transform,←covary_spectrum]
  exact Finset.sum_congr rfl (fun t _=>congrArg (θ t*·) (hv t).symm)
end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end

set_option autoImplicit false
set_option maxHeartbeats 1300000
noncomputable section
namespace ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
open Filter ReciprocalSums.Selmer ReciprocalSums.Frobenius ReciprocalSums.EllipticCurves.Derivative IntermediateField
open Tate Return Return.Landing
open _root_.ReciprocalSums.EllipticCurves.Center.Receiver.CM.Dyadic
open scoped Classical Topology
local notation "K₂" => ℂ_[2]

variable {A:Type} [CommRing A] [IsDedekindDomain A] [Fintype (ClassGroup A)]
    {p N n q:ℕ} {π:A→+*ZMod N} {f:Form p N} {o:Oriented A f}
    {R:Reps A N q} {z:ClassGroup A→ℤ_[2]} {e:A→+*ℤ_[2]} {ιc:AA→+*ℂ}
    {χ:Quad ℚ} {b:cutGroup χ→*Multiplicative ℤ_[2]}
    {m:ℚ}

variable {r h:ℕ} [Fact r.Prime] {P:Split A r}
    {L:(ZMod r)ˣ→*Multiplicative (ZMod (2^h))} {a:ClassGroup A→ZMod (2^h)}
    {ψ:cutGroup χ→*Multiplicative (ZMod (2^h))} {π₀:A→+*ZMod N}
    {R':Reps A N r} {hm:m≠0} {hl:m≠1} {J:Model} {l:ℤ}


theorem slide_high (T:Angle.Table o π π₀ ιc e R' P hm hl J l z b L a ψ)
    (D:Fibre e o n) (g:cutGroup χ) (l':ℤ) :
    Slide (Angle.coord₂ L a z) (Angle.raised ιc J m l' o π R' P D) g
      (red n (b g).toAdd,(ψ g).toAdd):=by
  obtain ⟨τ,hτ⟩:=T.coord n D g
  refine ⟨τ,fun i=>⟨(hτ i).1,?_⟩⟩
  change actHom m g.val (l' • read ιc J m (point π o (Angle.deep D R' P i))) =
    l' • read ιc J m (point π o (Angle.deep D R' P (τ i)))
  rw [map_zsmul]
  exact congrArg (l' • ·) (move_value J m (g:=g.val)
    (P:=point π o (Angle.deep D R' P i)) (Q:=point π o (Angle.deep D R' P (τ i))) (hτ i).2)

theorem slide_center (T:Angle.Table o π π₀ ιc e R' P hm hl J l z b L a ψ)
    (g:cutGroup χ) (l':ℤ) :
    Slide (Angle.address L a) (Angle.pay ιc J m l' o π₀ R' P) g (ψ g).toAdd:=by
  obtain ⟨τ,hτ⟩:=T.centerMark g
  refine ⟨τ,fun i=>⟨(hτ i).1,?_⟩⟩
  change actHom m g.val (l' • read ιc J m (point π₀ o (Angle.layer R' P i))) =
    l' • read ιc J m (point π₀ o (Angle.layer R' P (τ i)))
  rw [map_zsmul]
  exact congrArg (l' • ·) (move_value J m (g:=g.val)
    (P:=point π₀ o (Angle.layer R' P i)) (Q:=point π₀ o (Angle.layer R' P (τ i))) (hτ i).2)

end ReciprocalSums.EllipticCurves.Center.Receiver.CM.AxisPair.Pulse
end
