import ReciprocalSums.PrimeSelection.CrossPMod
import ReciprocalSums.TateModule.TateUnramified

/-! Odd inertia on the split cubic.  It need not fix √α, but fixes i, so the
two diagonal corrections on the actual four-torsion are equal. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open G5.CTSk ReciprocalSums.TateModule ReciprocalSums.Frobenius Filter
open ReciprocalSums.Selmer (Ω Γ ι emb_zero quadratic_sign sign sign_one sign_neg_one)
open ReciprocalSums.EllipticCurves (adjusted)
open scoped Classical Topology
set_option autoImplicit false
set_option maxHeartbeats 1000000
variable {α β : ℚ} {p : ℕ} {σ : GI}

private def flipDigit (a : ℤˣ) : ℤ := if a = 1 then 0 else 2

private theorem det_digits (a b c : ℤˣ) :
    ((↑(1 + flipDigit a) : ZMod (2^2)) * ↑(1 + flipDigit a)
      - ↑(flipDigit c) * ↑(flipDigit b)) = 1 := by
  rcases Int.units_eq_one_or a with rfl | rfl <;>
    rcases Int.units_eq_one_or b with rfl | rfl <;>
      rcases Int.units_eq_one_or c with rfl | rfl <;> unfold flipDigit <;> decide

private theorem root_change {x : Ω ℚ} {a : ℚ} (hx : x^2=ι ℚ a) (g : GI) :
    ∃ u : ℤˣ, g x = sign (Ω ℚ) u * x := by
  rcases quadratic_sign hx g with h|h
  · exact ⟨1,by simpa using h⟩
  exact ⟨-1,by simpa using h⟩

private theorem twin_sign {x y : Ω ℚ} (ha : α ≠ 0)
    (hx : x^2=ι ℚ (-α)) (hy : y^2=ι ℚ α) (ho : ¬p∣2) (hg : AtInertia p σ)
    {u : ℤˣ} (hu : σ y = sign (Ω ℚ) u * y) : σ x = sign (Ω ℚ) u * x := by
  have hα := emb_zero ha
  have hn : y ≠ 0 := fun he => hα (by rw [←hy,he]; norm_num)
  have hi : (x/y)^2=ι ℚ (-1) := by rw [div_pow,hx,hy,map_neg,map_neg,map_one,neg_div,div_self hα]
  have ht := ReciprocalSums.Shear.inertia_i ho hg hi
  calc
    σ x = σ (x/y*y) := by rw [div_mul_cancel₀ _ hn]
    _ = sign (Ω ℚ) u * x := by
      rw [map_mul,ht,hu,mul_left_comm,div_mul_cancel₀ _ hn]

private theorem det_four_on (ha : α≠0) (hb : β≠0) (hab : α≠β)
    (U : Axes (Geom α β)) (hP : U.P.point 1=geomTor ha hb hab 1 (-1))
    (hQ : U.Q.point 1=geomTor ha hb hab (-1) 1)
    (ho : ¬p∣2) (hg : AtInertia p σ) : digits 2 (action U σ).det=1 := by
  let P := U.P.point 2
  let Q := U.Q.point 2
  have p2 : P+P=U.P.point 1 := U.P.step 1
  have q2 : Q+Q=U.Q.point 1 := U.Q.step 1
  obtain ⟨hr,hi⟩ := roots_sq P
  obtain ⟨hu,hs⟩ := roots_sq Q
  rw [p2,hP] at hr hi
  rw [q2,hQ] at hu hs
  have hr' : (roots P).1 ^ 2 = ι ℚ (α*β) := by simpa [geomTor,T₀,adjusted] using hr
  have hi' : (roots P).2 ^ 2 = ι ℚ (-α) := by simpa [geomTor,T₀,adjusted,ha] using hi
  have hu' : (roots Q).1 ^ 2 = ι ℚ α := by simpa [geomTor,Ta,adjusted,ha] using hu
  have hs' : (roots Q).2 ^ 2 = ι ℚ (α*(α-β)) := by simpa [geomTor,Ta,adjusted] using hs
  obtain ⟨a,he⟩ := root_change hu' σ
  obtain ⟨b,hb'⟩ := root_change hr' σ
  obtain ⟨c,hc⟩ := root_change hs' σ
  have hP' := (roots_action_iff ha hb hab P σ (geom_fixed_of_two ha hb hab _
    (by rw [p2]; exact U.span.p2) σ) b a).mpr ⟨hb', twin_sign ha hi' hu' ho hg he⟩
  have hQ' := (roots_action_iff ha hb hab Q σ (geom_fixed_of_two ha hb hab _
    (by rw [q2]; exact U.span.q2) σ) a c).mpr ⟨he,hc⟩
  have shift (u v : ℤˣ) : combine U 2 (flipDigit v) (flipDigit u) = geomTor ha hb hab u v := by
    rcases Int.units_eq_one_or u with rfl | rfl <;>
      rcases Int.units_eq_one_or v with rfl | rfl <;>
      simp [combine,flipDigit,two_zsmul,show U.P.point 2+U.P.point 2=_ from p2,
        show U.Q.point 2+U.Q.point 2=_ from q2,hP,hQ,geomTor,t01]
  have h₁ : combine U 2 (1+flipDigit a) (flipDigit b)=rho α β σ (U.P.point 2) := by
    rw [←zero_add (flipDigit b),combine_add,shift,rho_apply,hP']
    simp [combine,P]
  have h₂ : combine U 2 (flipDigit c) (1+flipDigit a)=rho α β σ (U.Q.point 2) := by
    rw [←zero_add (flipDigit c),combine_add,shift,rho_apply,hQ']
    simp [combine,Q]
  have hx : Describes U (rho α β σ) (action U σ) := matrix_spec _ _ _
  have hy := coefficient_pair U hx.1 h₁
  have hz := coefficient_pair U hx.2 h₂
  rw [Matrix.det_fin_two,map_sub,map_mul,map_mul,hy.1,hy.2,hz.1,hz.2]
  exact det_digits a b c

variable (U : Axes (Geom α β))

theorem det_four (ha : α≠0) (hb : β≠0) (hab : α≠β)
    (ho : ¬p∣2) (hg : AtInertia p σ) : digits 2 (action U σ).det=1 := by
  have h := geom_frame ha hb hab
  obtain ⟨P,hP⟩ := construct h
  obtain ⟨Q,hQ⟩ := construct h.swap
  let V : Axes (Geom α β) := ⟨P,Q,by rw [hP,hQ];exact h⟩
  have he : (action U σ).det=(action V σ).det :=
    (across_invariants U V (matrix_spec _ (rho α β) σ) (matrix_spec _ (rho α β) σ)
      (f:=AddMonoidHom.id _) (g:=AddMonoidHom.id _ + AddMonoidHom.id _)
      (fun _ => rfl) (fun _ => rfl)).1
  rw [he]
  exact det_four_on ha hb hab V hP hQ ho hg

theorem action_stable (n : ℕ) (σ : GI) :
    ∀ᶠ τ : GI in 𝓝 σ, digitMat n (action U τ) = digitMat n (action U σ) := by
  have hc : Tendsto (fun τ : Γ ℚ => σ⁻¹ * τ) (𝓝 σ) (𝓝 1) := by
    have h : Continuous (fun τ : Γ ℚ => σ⁻¹ * τ) := by fun_prop
    simpa only [ContinuousAt,inv_mul_cancel] using h.continuousAt (x:=σ)
  have he (P : Geom α β) : ∀ᶠ τ : Γ ℚ in 𝓝 σ, act (stable α β) τ P=act (stable α β) σ P := by
    filter_upwards [hc.eventually (act_stabilizer (stable α β) P)] with τ hτ
    have hh := act_mul (h:=stable α β) σ (σ⁻¹ * τ) P
    rw [mul_inv_cancel_left,hτ] at hh
    exact hh
  filter_upwards [he (U.P.point n),he (U.Q.point n)] with τ hp hq
  exact matrix_equal U (matrix_spec U (rho α β) τ) (matrix_spec U (rho α β) σ) n hp hq

def detAction : GI →* ℤ_[2] := Matrix.detMonoidHom.comp (action U)

theorem detAction_open (n : ℕ) : ∀ᶠ τ : GI in 𝓝 1, digits n (detAction U τ)=1 := by
  filter_upwards [action_stable U n 1] with τ h
  change digits n (action U τ).det=1
  rw [digit_det,h,map_one,map_one,Matrix.det_one]

theorem det_inertia (ha : α≠0) (hb : β≠0) (hab : α≠β)
    (hp : p.Prime) (ho : ¬p∣2) (hg : AtInertia p σ) : detAction U σ=1 :=
  ReciprocalSums.TameRamification.trivial_inertia hp ho hg (detAction U) (detAction_open U)
    (det_four U ha hb hab ho hg)


def reducedDet (L : Subgroup GI) (n : ℕ) : L →* (ZMod (2^n))ˣ :=
  (((digits n).toMonoidHom.comp (detAction U)).comp L.subtype).toHomUnits

theorem reducedDet_cont (L : Subgroup GI) (n : ℕ) :
    Continuous (reducedDet U L n) := by
  apply continuous_of_continuousAt_one (reducedDet U L n)
  rw [ContinuousAt,map_one]
  apply Filter.Tendsto.congr' _ (tendsto_const_nhds (x:=(1 : (ZMod (2^n))ˣ)))
  have ht : Tendsto (fun x : L => x.val) (𝓝 1) (𝓝 (1:GI)) :=
    continuous_subtype_val.continuousAt
  filter_upwards [ht.eventually (detAction_open U n)] with x h
  exact Units.ext h.symm

theorem common_det (ha : α≠0) (hb : β≠0) (hab : α≠β) {L : Subgroup GI} (τ : L)
    (hc : ∀ (B : Type) [CommGroup B] [TopologicalSpace B] [T2Space B] (φ : L →* B),
      Continuous φ → (∀ g : L, g.val ∈ OddInertia L → φ g=1) → φ τ=1) :
    (action U τ.val).det=1 := by
  apply PadicInt.ext_of_toZModPow.mp
  intro n
  have h : reducedDet U L n τ=1 := by
    apply hc _ _ (reducedDet_cont U L n)
    rintro g ⟨_,p,hp,ho,hg⟩
    apply Units.ext
    change digits n (detAction U g.val)=1
    rw [det_inertia U ha hb hab hp ho hg,map_one]
  rw [map_one]
  exact congrArg Units.val h

end ReciprocalSums.CrossPrime.Triad
