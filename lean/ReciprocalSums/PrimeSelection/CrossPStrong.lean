import ReciprocalSums.PrimeSelection.CrossPCrossed
import ReciprocalSums.PrimeSelection.CrossPFrob

/-! The central correction can be made inside the subgroup fixing
sqrt(2).  The signs of a finite family of radicals over that field
are consequently preserved, not merely the cyclotomic action. -/
noncomputable section
namespace ReciprocalSums.CrossPrime.Govern
open ReciprocalSums.Selmer ReciprocalSums.EllipticCurves.Tower ReciprocalSums.TameSymbols ReciprocalSums.Frobenius ReciprocalSums.Arithmetic.Twisted
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 800000

def StrongCross (a c:Mark) : Prop :=
  ∀ z:Ω ℚ, z^2=2 → ∃ g j : Γ ℚ, code a g=0 ∧ (code c g).1=1 ∧
    code a j=(0,1) ∧ g z=z ∧ j z=z

private theorem pivot_flip {a b c : ℚ} {x y z : Ω ℚ}
    (h : Triad.SeparateRad a b c) (hc : 0 < c)
    (hx : x^2 = ι ℚ a) (hy : y^2 = ι ℚ b) (hz : z^2 = ι ℚ c) :
    ∃ σ : Γ ℚ, σ x = x ∧ σ y = -y ∧ σ z = z := by
  obtain ⟨τ,ht,hts⟩ := independent_flip h.1 h.2.1 hx hy
  rcases quadratic_sign hz τ with hti|hti
  · exact ⟨τ,ht,hts,hti⟩
  have hp : (y*z)^2 = ι ℚ (b*c) := by rw [mul_pow,hy,hz,map_mul]
  obtain ⟨σ,hσ,hs⟩ := independent_flip h.2.2.1 h.2.2.2 hx hp
  have nz : z ≠ 0 := by
    intro he
    rw [he] at hz
    exact emb_zero hc.ne' (by simpa using hz.symm)
  rw [map_mul] at hs
  rcases quadratic_sign hz σ with hi|hi
  · rw [hi,←neg_mul] at hs
    exact ⟨σ,hσ,mul_right_cancel₀ nz hs,hi⟩
  rw [hi,mul_neg,neg_inj] at hs
  have hs' := mul_right_cancel₀ nz hs
  exact ⟨τ*σ, by rw [AlgEquiv.mul_apply,hσ,ht],
    by rw [AlgEquiv.mul_apply,hs',hts],
    by rw [AlgEquiv.mul_apply,hi,map_neg,hti,neg_neg]⟩

private theorem bit_zero_of_fixed {ξ : Quad ℚ} {z : Ω ℚ} {σ : Γ ℚ}
    (hz : z≠0) (ax : ∀ τ : Γ ℚ, τ z=ReciprocalSums.Selmer.sign (Ω ℚ) (ξ τ)*z) (h : σ z=z) :
    bits ξ σ=0 := by
  have hs : ξ σ=1 := by
    apply sign_inj (Ω ℚ)
    rw [sign_one]
    exact mul_right_cancel₀ hz ((ax σ).symm.trans (h.trans (one_mul z).symm))
  simp [bits,hs]

private theorem bit_one_of_neg {ξ : Quad ℚ} {z : Ω ℚ} {σ : Γ ℚ}
    (hz : z≠0) (ax : ∀ τ : Γ ℚ, τ z=ReciprocalSums.Selmer.sign (Ω ℚ) (ξ τ)*z) (h : σ z= -z) :
    bits ξ σ=1 := by
  have hs : ξ σ= -1 := by
    apply sign_inj (Ω ℚ)
    rw [sign_neg_one]
    exact mul_right_cancel₀ hz ((ax σ).symm.trans (h.trans (neg_one_mul z).symm))
  simp [bits,hs]


theorem strong_of_pivots {α β p : ℚ} {ξ η ζ δ : Quad ℚ}
    (ha : Triad.RadicalFrame α β)
    (hs : Triad.SeparateRad α (β*p) (α*(α-β)))
    (ht : Triad.SeparateRad α (β*p*2) (α*(α-β)))
    (hu : Triad.SeparateRad α (α*(α-β)) 2)
    (hξ : Cuts α ξ) (hη : Cuts (α*(α-β)) η) (hζ : Cuts (β*p) ζ) :
    StrongCross (ξ,η) (ζ,δ) := by
  intro v hv
  have hv' : v^2=ι ℚ 2 := by rw [hv,map_ofNat]
  have nv : v≠0 := by intro h; rw [h] at hv; norm_num at hv
  obtain ⟨x,hx,sx,ax⟩ := hξ
  obtain ⟨y,hy,sy,ay⟩ := hη
  obtain ⟨z,hz,sz,az⟩ := hζ
  have hm := mul_pos (ha.pos.trans ha.lt) (sub_pos.mpr ha.lt)
  have hev : ∃ g:Γ ℚ, g x=x ∧ g z= -z ∧ g y=y ∧ g v=v := by
    obtain ⟨τ,tx,tz,ty⟩ := pivot_flip hs hm sx sz sy
    rcases quadratic_sign hv' τ with e|e
    · exact ⟨τ,tx,tz,ty,e⟩
    obtain ⟨σ,hσ,hσz,hσy⟩ := pivot_flip ht hm sx
      (show (z*v)^2=ι ℚ (β*p*2) by rw [mul_pow,sz,hv',map_mul (ι ℚ) (β*p) 2]) sy
    rw [map_mul] at hσz
    rcases quadratic_sign hv' σ with f|f
    · rw [f,←neg_mul] at hσz
      exact ⟨σ,hσ,mul_right_cancel₀ nv hσz,hσy,f⟩
    rw [f,mul_neg,neg_inj] at hσz
    have hσz' := mul_right_cancel₀ nv hσz
    exact ⟨τ*σ,by rw [AlgEquiv.mul_apply,hσ,tx],by rw [AlgEquiv.mul_apply,hσz',tz],
      by rw [AlgEquiv.mul_apply,hσy,ty],by rw [AlgEquiv.mul_apply,f,map_neg,e,neg_neg]⟩
  obtain ⟨g,gu,gv,gw,gfix⟩ := hev
  obtain ⟨j,ju,jv,jfix⟩ := pivot_flip hu (by norm_num) sx sy hv'
  exact ⟨g,j,Prod.ext (bit_zero_of_fixed hx ax gu) (bit_zero_of_fixed hy ay gw),
    bit_one_of_neg hz az gv,Prod.ext (bit_zero_of_fixed hx ax ju) (bit_one_of_neg hy ay jv),
    gfix,jfix⟩

private theorem comm_fixed {x:Ω ℚ} {g j:Γ ℚ}
    (hg:g (x^2)=x^2) (hj:j (x^2)=x^2) : (g*j*(j*g)⁻¹) x=x := by
  have eq : (g*j) x=(j*g) x := by
    rw [map_pow] at hg hj
    rcases sq_eq_sq_iff_eq_or_eq_neg.mp hg with a|a <;>
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hj with b|b <;>
      simp only [AlgEquiv.mul_apply,a,b,map_neg,neg_neg]
  have he : (g*j*(j*g)⁻¹) ((j*g) x)=(j*g) x := by
    rw [←AlgEquiv.mul_apply,inv_mul_cancel_right,eq]
  have hs : ((j*g) x)^2=x^2 := by rw [←map_pow,AlgEquiv.mul_apply,hg,hj]
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hs with u|u
  · rwa [u] at he
  rwa [u,map_neg,neg_inj] at he

theorem Governs.center {a c:Mark} {h:Γ ℚ→Scalar}
    (hh:Governs a c h) (hp:StrongCross a c) {z:Ω ℚ} (hz:z^2=2) :
    ∃ κ:Γ ℚ, h κ=1 ∧ code a κ=0 ∧ code c κ=0 ∧
      (∀ y:Ω ℚ, IsOfFinOrder y → κ y=y) ∧ κ z=z ∧
      ∀ (d e:ℤ) (x:Ω ℚ), x^2=(d:Ω ℚ)+(e:Ω ℚ)*z → κ x=x := by
  obtain ⟨g,j,hg,hc,hj,fg,fj⟩ := hp z hz
  let t := g*j*(j*g)⁻¹
  have kill (b:Mark) : code b t=0 := by
    rw [show t=g*j*(j*g)⁻¹ from rfl,code_mul,code_inv,code_mul,code_mul]
    abel
  have hl := hh.law t (j*g)
  rw [show t*(j*g)=g*j by unfold t;group,hh.prod j g,hh.prod g j] at hl
  simp only [plane,hg,hc,hj,kill,br,Prod.fst_zero,Prod.snd_zero,
    zero_mul,mul_zero,mul_one,add_zero,sub_zero] at hl
  refine ⟨t,by linear_combination hl - twice 1,kill a,kill c,?_,?_,?_⟩
  · intro y hy
    rw [show t=switch g⁻¹ j⁻¹ by unfold t switch;group]
    exact switch_root_of_unity _ _ hy
  · exact comm_fixed (by rw [map_pow,fg]) (by rw [map_pow,fj])
  intro d e x hx
  exact comm_fixed (by rw [hx,map_add,map_intCast,map_mul,map_intCast,fg])
    (by rw [hx,map_add,map_intCast,map_mul,map_intCast,fj])

end ReciprocalSums.CrossPrime.Govern
