import ReciprocalSums.CMForms.CMNormLaw
import ReciprocalSums.Descent.ComplexMultiplication.CMDelta

/-! The actual discriminant quotient, with one old half-period
transported to every odd neighbour. Integral and character assertions
are in the same algebraic closure and at the same residue map. -/
set_option autoImplicit false
set_option maxHeartbeats 720000
noncomputable section
namespace ReciprocalSums.ComplexMultiplication.Analytic.Frame
open ReciprocalSums.EllipticCurves ReciprocalSums.EllipticCurves.Center ReciprocalSums.EllipticCurves.Center.Receiver ReciprocalSums.ComplexMultiplication.Norm
open ReciprocalSums.EllipticCurves.Good ReciprocalSums.EllipticCurves.CM ReciprocalSums.EllipticCurves.TameLine ReciprocalSums.Frobenius ReciprocalSums.Selmer
open ReciprocalSums.EllipticCurves.Center.Receiver.CM.WD ReciprocalSums.EllipticCurves.Center.Receiver.CM.InertDisk Finset
open scoped Classical

variable {ι : AA →+* ℂ} {L : PeriodPair} {a b : ℂ} {q : ℕ} [Fact q.Prime]
variable (D : Frame ι L a b)

theorem ends (d : Option (ZMod q)) (hq : 2<q) :
    D.child d 0=0 ∧ D.child d 1=1 := by
  obtain ⟨H,_,h⟩ := D.actual_child d hq
  have ha : WP.x L a b a=0 := by simp [WP.x]
  have hb : WP.x L a b b=1 := div_self (sub_ne_zero.mpr D.D.hd)
  have ha' : WP.x (neighbour L d) a b a=0 := by simp [WP.x]
  have hb' : WP.x (neighbour L d) a b b=1 := div_self (sub_ne_zero.mpr H.D.hd)
  exact ⟨ι.injective ((h a H.D.ha 0 ((map_zero ι).trans ha.symm)).trans
    (ha'.trans (map_zero ι).symm)),ι.injective ((h b H.D.hb 1 ((map_one ι).trans hb.symm)).trans
    (hb'.trans (map_one ι).symm))⟩

def ratio (d : Option (ZMod q)) (x : AA) := kappa (D.child d x) (D.child d D.μ)

private theorem k0 (v : AA) : kappa 0 v=16*(1-v)^2/v := by
  unfold kappa A B
  ring_nf

private theorem k1 (v : AA) : kappa 1 v=16*v^2/(1-v) := by
  unfold kappa A B
  ring_nf

private theorem k2 (v : AA) : kappa v v=(-16)/(v*(1-v)) := by
  unfold kappa A B
  rw [show 3*v^2-2*(1+v)*v+v= -(v*(1-v)) by ring,div_neg]
  rw [show (3*v-1-v)^2-4*(-(v*(1-v)))=1 by ring,mul_one,neg_div]

theorem norm_ratio (hq : 2<q) {x : AA} (hx : x=0 ∨ x=1 ∨ x=D.μ) :
    (∏ d : Option (ZMod q), D.ratio d x) = (kappa x D.μ)^(q+1) := by
  have he := D.product_law hq
  unfold ratio
  rcases hx with rfl|rfl|rfl
  · simp_rw [fun d => (D.ends (q:=q) d hq).1,k0]
    rw [prod_div_distrib,prod_mul_distrib,prod_const,prod_pow,he.1,he.2,
      card_univ,Fintype.card_option,ZMod.card,div_pow,mul_pow,←pow_mul,←pow_mul,
      Nat.mul_comm (q+1) 2]
  · simp_rw [fun d => (D.ends (q:=q) d hq).2,k1]
    rw [prod_div_distrib,prod_mul_distrib,prod_const,prod_pow,he.1,he.2,
      card_univ,Fintype.card_option,ZMod.card,div_pow,mul_pow,←pow_mul,←pow_mul,
      Nat.mul_comm (q+1) 2]
  · simp_rw [k2]
    rw [prod_div_distrib,prod_mul_distrib,prod_const,he.1,he.2,card_univ,
      Fintype.card_option,ZMod.card,div_pow,mul_pow]

variable {k : Type} [Field k] {ρ : ZI →+* k}

private theorem spNat (ρ : ZI →+* k) (i : ℕ) : Sp ρ i i := by
  simpa only [map_natCast] using Sp.integral ρ (i:ZI)

private theorem spKap {x y : AA} {u v : k} (h : Sp ρ x u) (g : Sp ρ y v)
    (hb : B u v≠0) : Sp ρ (kappa x y) (kappa u v) := by
  have ha : Sp ρ (A x y) (A u v) := by
    simpa only [Nat.cast_ofNat,A] using spSub (spSub ((spNat ρ 3).mul h) (Sp.one ρ)) g
  have hd : Sp ρ (B x y) (B u v) := by
    simpa only [Nat.cast_ofNat,B] using (spSub ((spNat ρ 3).mul (power h 2))
      (((spNat ρ 2).mul ((Sp.one ρ).add g)).mul h)).add g
  simpa only [Nat.cast_ofNat,kappa] using spDiv ((spNat ρ 16).mul
    (spSub (power ha 2) ((spNat ρ 4).mul hd))) hd hb

variable {χ : Quad ℚ} {σ : inertiaOver χ ρ}

theorem good_ratio [CharP k q] (hq : 2<q) {x : AA} (hx : x=0 ∨ x=1 ∨ x=D.μ)
    (hw : Wave q σ D) :
    ∃ v : k, v≠0 ∧ Sp ρ (kappa x D.μ) v ∧ ∀ d : Option (ZMod q),
      Sp ρ (D.ratio d x) (v^q) := by
  obtain ⟨w,h₀,hμ⟩ := hw.1.1.1
  have h₁ := hw.1.1.2.equiv (spSub (Sp.one ρ) hμ)
  have lift : ∃ u : k, Sp ρ x u ∧ (u=0 ∨ u=1 ∨ u=w) := by
    rcases hx with rfl|rfl|rfl
    · exact ⟨0,Sp.zero ρ,.inl rfl⟩
    · exact ⟨1,Sp.one ρ,.inr (.inl rfl)⟩
    · exact ⟨w,hμ,.inr (.inr rfl)⟩
  obtain ⟨u,hu,hr⟩ := lift
  have h₂ : (B u w)^2*((A u w)^2-4*B u w)=w^2*(1-w)^2 := by
    rcases hr with rfl|rfl|rfl <;> unfold A B <;> ring
  have h₃ : (B u w)^2*((A u w)^2-4*B u w)≠0 := by
    rw [h₂]
    exact mul_ne_zero (pow_ne_zero 2 h₀) (pow_ne_zero 2 h₁)
  have hd : B u w≠0 := fun h => (left_ne_zero_of_mul h₃) (by rw [h];norm_num)
  have h₂k : (2:k)≠0 := by
    have h : ((2:ℕ):k)≠0 := fun he => hq.not_ge (Nat.le_of_dvd (by decide)
      ((CharP.cast_eq_zero_iff k q 2).mp he))
    simpa only [Nat.cast_ofNat] using h
  have h₄ : (16:k)≠0 := by
    rw [show (16:k)=(2:k)^4 by norm_num]
    exact pow_ne_zero 4 h₂k
  refine ⟨kappa u w,div_ne_zero (mul_ne_zero h₄ (right_ne_zero_of_mul h₃)) hd,
    spKap hu hμ hd,?_⟩
  intro d
  let φ := _root_.frobenius k q
  have hf : B (φ u) (φ w)≠0 := by
    have hφ : φ (B u w)≠0 := fun h => hd (φ.injective (h.trans (map_zero φ).symm))
    simpa [B,map_ofNat] using hφ
  have hr := spKap (u:=φ u) (v:=φ w) (hw.2.1 d _ _ hu) (hw.2.1 d _ _ hμ) hf
  have he : kappa (φ u) (φ w)=φ (kappa u w) := by simp [kappa,A,B,map_ofNat]
  rw [he] at hr
  exact hr

theorem cyclic_ratio {x : AA} (hx : x=0 ∨ x=1 ∨ x=D.μ) (hw : Wave q σ D)
    (d : Option (ZMod q)) :
    (∃ e : Fin (q+1) ≃ Option (ZMod q), ∀ i : Fin (q+1),
      (σ^i.val).val.val (D.ratio d x)=D.ratio (e i) x) ∧
    (σ^(q+1)).val.val (D.ratio d x)=D.ratio d x := by
  have hg (g : inertiaOver χ ρ) := (hw.1.2 g.val.val g.property).choose
  have ht (g : inertiaOver χ ρ) : g.val.val x=x := by
    rcases hx with rfl|rfl|rfl
    · exact map_zero _
    · exact map_one _
    · exact hg g
  obtain ⟨e,he,hb⟩ := hw.2.2 d
  constructor
  · refine ⟨e,fun i => ?_⟩
    simp only [ratio,kappa,A,B,map_div₀,map_mul,map_sub,map_add,map_pow,map_ofNat,map_one,he,hg,ht]
  · simp only [ratio,kappa,A,B,map_div₀,map_mul,map_sub,map_add,map_pow,map_ofNat,map_one,hb,hg,ht]

end ReciprocalSums.ComplexMultiplication.Analytic.Frame
