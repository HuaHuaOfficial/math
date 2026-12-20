import ReciprocalSums.GaloisActions.CrossGDet
import ReciprocalSums.Diophantine.RealTorsion

/-! Genuine crossed cubic: the same axes, real involution and cut-group
action govern the auxiliary-prime approximation and the fixed vector. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
noncomputable section
namespace ReciprocalSums.CrossPrime.Triad
open ReciprocalSums.Selmer (Γ Quad Ω Cuts)
open ReciprocalSums.Frobenius ReciprocalSums.TateModule ReciprocalSums.Shear Filter
open ReciprocalSums.EllipticCurves.Center (cutGroup)
open ReciprocalSums.EllipticCurves.TateImage (RealConj ModFour Full odd_image squareAt reflect cyclo
  open_cut open_fixed with_square cut_test inert_residue frob_dyadic odd_cyclo square_ident
  reps_at tower_descend)
open scoped Classical Topology
variable {α β : ℚ} {χ : Quad ℚ} {τ g : Γ ℚ} {U : Axes (Geom α β)}
   {η : cutGroup χ} {p a L ℓ : ℕ}

structure Base (α β : ℚ) (U : Axes (Geom α β)) (χ : Quad ℚ) (τ : Γ ℚ) : Prop where
  order : τ^2=1
  outside : χ τ = -1
  layer : ModFour (overCut U χ)
  full : Full (overCut U χ)

structure RealBase (α β : ℚ) (U : Axes (Geom α β)) (χ : Quad ℚ) (τ : Γ ℚ)
    : Prop extends Base α β U χ τ where
  real : RealConj τ
  trace : (action U τ).trace=0

theorem RadicalFrame.real_tower (h : RadicalFrame α β) (ht : RealConj τ) :
    ∃ (V : Axes (Geom α β)) (B : ℕ), Four V τ ∧
      ∀ p > B, p.Prime → ∀ χ : Quad ℚ, Cuts (-(p:ℚ)) χ → RealBase α β V χ τ := by
  obtain ⟨V,B,hV,tr,hF⟩ := h.tower ht
  refine ⟨V,B,hV,?_⟩
  intro p hp hpr χ hχ
  obtain ⟨hl,hf⟩ := hF p hp hpr χ hχ
  exact ⟨⟨ht.order,ht.outside hpr.pos hχ,hl,hf⟩,ht,tr⟩

theorem odd_cut (d : Base α β U χ τ) (η : cutGroup χ) (j : ℕ) :
    χ ((τ*η.val)^(2*j+1)) = -1 := by
  have he : χ η.val=1 := η.property
  rw [map_pow,map_mul,d.outside,he,mul_one,odd_image (by norm_num)]

theorem odd_action (d : Base α β U χ τ) (hη : overCut U χ η=1) (j : ℕ) :
    action U ((τ*η.val)^(2*j+1))=action U τ := by
  change action U η.val=1 at hη
  rw [map_pow,map_mul,hη,mul_one,odd_image (by rw [←map_pow,d.order,map_one])]

theorem finite_action (U : Axes (Geom α β)) (n : ℕ) :
    ∀ᶠ x : Γ ℚ in 𝓝 1, digitMat n (action U x)=1 := by
  filter_upwards [action_stable U n 1] with x hx
  rw [hx,map_one,map_one]

structure Auxiliary (U : Axes (Geom α β)) (χ : Quad ℚ) (τ : Γ ℚ)
    (p n L ℓ : ℕ) (g : Γ ℚ) : Prop where
  prime : ℓ.Prime
  fresh : L<ℓ
  past : p<ℓ
  odd : 2<ℓ
  frob : AbsoluteFrob ℓ g
  sign : χ g = -1
  inert : ¬IsSquare (-(p:ZMod ℓ))
  minus : 2^(n+1) ∣ ℓ+1
  close : digitMat n (action U g) = digitMat n (action U τ)
  trace : ReciprocalSums.TateModule.digits n (action U g).trace=0
  square : digitMat n (action U (g^2))=1

theorem RealBase.auxiliary (d : RealBase α β U χ τ) (hp : 0<p)
    (hχ : Cuts (-(p:ℚ)) χ) (hη : overCut U χ η=1) (hc : cyclo η.val=1)
    (n L : ℕ) {Q : cutGroup χ → Prop} (hQ : ∀ᶠ x in 𝓝 1, Q x) :
    ∃ (ℓ : ℕ) (g : Γ ℚ) (j : ℕ), Auxiliary U χ τ p n L ℓ g ∧
      Q (((reflect χ τ η*η)^(2*j+1))⁻¹*squareAt χ g) := by
  obtain ⟨ζ,hζ⟩ := IsAlgClosed.exists_pow_nat_eq (-1:Ω ℚ) (by positivity : 0<2^n)
  have hP := ((open_cut χ).and (finite_action U n)).and (open_fixed ζ)
  obtain ⟨ℓ,hℓ,hL,g,j,hg,⟨⟨h₁,h₂⟩,h₃⟩,he⟩ :=
    with_square (τ*η.val) (max 2 (max p L)) hP (cut_test hQ)
  let _ : Fact ℓ.Prime := ⟨hℓ⟩
  have hl : 2<ℓ := by omega
  have hb : p<ℓ := by omega
  let a := (τ*η.val)^(2*j+1)
  have hs : χ g= -1 := by
    calc
      _ = χ (a*(a⁻¹*g)) := by rw [mul_inv_cancel_left]
      _ = -1 := by rw [map_mul,h₁,mul_one]; exact odd_cut d.toBase η j
  have hm : digitMat n (action U g) = digitMat n (action U τ) := by
    calc
      _ = digitMat n (action U (a*(a⁻¹*g))) := by rw [mul_inv_cancel_left]
      _ = _ := by
        rw [map_mul,map_mul,h₂,mul_one]
        exact congrArg (digitMat n) (odd_action d.toBase hη j)
  refine ⟨ℓ,g,j,⟨hℓ,by omega,hb,hl,hg,hs,inert_residue hp hl hb hχ hg hs,?_,hm,?_,?_⟩,?_⟩
  · apply frob_dyadic hl hg hζ
    calc
      _ = (a*(a⁻¹*g)) ζ * ζ := by rw [mul_inv_cancel_left]
      _ = 1 := by rw [AlgEquiv.mul_apply,h₃]; exact odd_cyclo d.real hc hζ j
  · have ht : ReciprocalSums.TateModule.digits n (action U g).trace =
        ReciprocalSums.TateModule.digits n (action U τ).trace := by
      rw [Matrix.trace_fin_two,Matrix.trace_fin_two,map_add,map_add]
      exact congrArg₂ (·+·) (congrArg (fun A => A 0 0) hm) (congrArg (fun A => A 1 1) hm)
    rw [ht,d.trace,map_zero]
  · rw [map_pow,map_pow,hm,←map_pow,←map_pow,d.order,map_one,map_one]
  · rw [←square_ident d.order η]
    exact he _ rfl

private theorem close_abstract {M : Type} [AddCommGroup M] {U : Axes M}
    (d : Γ ℚ →* ReciprocalSums.Shear.End M)
    (he : digitMat a (matrix U d g)=digitMat a (matrix U d τ))
    (x : M) (hx : (2^a:ℕ) • x=0) : d g x=d τ x := by
  have hx' : (2^a:ℤ) • x=0 := by
    rw [show (2:ℤ)^a = ↑((2:ℕ)^a) by simp]
    rw [Nat.cast_smul_eq_nsmul ℤ,hx]
  obtain ⟨b,c,rfl⟩ := coordinates U a hx'
  have hf := matrix_spec U (d) g
  have ht := matrix_spec U (d) τ
  have hp := reps_at (n:=a) hf.1 ht.1 (congrArg (fun A => A 0 0) he)
    (congrArg (fun A => A 1 0) he)
  have hq := reps_at (n:=a) hf.2 ht.2 (congrArg (fun A => A 0 1) he)
    (congrArg (fun A => A 1 1) he)
  change d g (U.P.point a)=d τ (U.P.point a) at hp
  change d g (U.Q.point a)=d τ (U.Q.point a) at hq
  unfold combine
  rw [map_add,map_zsmul,map_zsmul,map_add,map_zsmul,map_zsmul,hp,hq]

theorem close_action (he : digitMat a (action U g)=digitMat a (action U τ))
    (x : Geom α β) (hx : (2^a:ℕ) • x=0) : G5.CTSk.act (stable α β) g x=G5.CTSk.act (stable α β) τ x :=
  close_abstract (U:=U) (rho α β) he x hx

theorem Auxiliary.fixed (h : Auxiliary U χ τ p a L ℓ g)
    (x : Geom α β) (hx : (2^a:ℕ) • x=0) : G5.CTSk.act (stable α β) (g^2) x=x := by
  have he : digitMat a (action U (g^2))=digitMat a (action U 1) := by
    rw [h.square,map_one,map_one]
  refine (close_action he x hx).trans ?_
  change rho α β 1 x=x
  rw [map_one]
  rfl

theorem RadicalFrame.primitive (h : RadicalFrame α β) (ht : RealConj τ) (n : ℕ) :
    ∃ x : Geom α β, G5.CTSk.act (stable α β) τ x=x ∧
      (2^n:ℕ) • x≠0 ∧ (2^(n+1):ℕ) • x=0 := by
  obtain ⟨V,hV⟩ := h.four ht
  let v := V.Q.point (2+n)
  have hv : (2^n:ℕ) • v=V.Q.point 2 := tower_descend V.Q 2 n
  have hc : (2^n:ℕ) • (v+rho α β τ v)=V.Q.point 1 := by
    rw [smul_add,←map_nsmul,hv,rho_apply,hV.1.2]
    exact V.Q.step 1
  refine ⟨v+rho α β τ v,?_,?_,?_⟩
  · change rho α β τ (v+rho α β τ v)=_
    rw [map_add]
    have hid : rho α β τ * rho α β τ = 1 := by rw [←map_mul,←pow_two,ht.order,map_one]
    have hv' : rho α β τ (rho α β τ v)=v := congrArg (fun A : ReciprocalSums.Shear.End (Geom α β) => A v) hid
    rw [hv',add_comm]
  · rw [hc]
    exact V.span.qn
  · rw [pow_succ',←smul_smul,hc,two_smul]
    exact V.span.q2

end ReciprocalSums.CrossPrime.Triad
