import DotsTateLayer

/-! CP181. The bracket in level four and the trace constraint on
congruence layers of determinant one. -/
noncomputable section
namespace DotsCurve.TateImage
open Matrix
variable {G : Type*} [Group G] {ρ : G →* T}
variable {g h : G} {n : ℕ} {A : T} {x y : F}

theorem near_of_red (h : red A = 1) : Near 1 A := by
  obtain ⟨X,hX⟩ := red_div (show red (A-1)=0 by rw [map_sub,h,map_one,sub_self])
  exact ⟨X,by rw [pow_one,←hX,add_sub_cancel]⟩

theorem Near.inv (h : Near n (ρ g)) : Near n (ρ g⁻¹) := by
  obtain ⟨X,hX⟩ := h
  have hi : ρ g * ρ g⁻¹ = 1 := by rw [←map_mul,mul_inv_cancel,map_one]
  rw [hX,Matrix.add_mul,Matrix.one_mul,Matrix.smul_mul] at hi
  refine ⟨-(X*ρ g⁻¹),?_⟩
  rw [smul_neg,←sub_eq_add_neg]
  exact eq_sub_of_add_eq hi

theorem Near.down (h : Near (n+1) A) : Near n A := by
  obtain ⟨X,hX⟩ := h
  exact ⟨(2:ℤ_[2]) • X,by rw [hX,pow_succ,mul_smul]⟩

theorem Near.sq (h : Near 1 A) : Near 2 (A^2) := by
  obtain ⟨X,rfl⟩ := h
  exact ⟨_,layer_sq X 0⟩

def word (g h : G) := g*h*(h*g)⁻¹

theorem bracket (hg : Layer 1 (ρ g) x) (hh : Layer 1 (ρ h) y) :
    Layer 2 (ρ (word g h)) (x*y-y*x) := by
  obtain ⟨X,hX,rfl⟩ := hg
  obtain ⟨Y,hY,rfl⟩ := hh
  have hn : Near 1 (ρ (h*g)) := by
    rw [map_mul]
    exact Near.mul ⟨Y,hY⟩ ⟨X,hX⟩
  have ht : ρ (g*h)-ρ (h*g) = (2:ℤ_[2])^2 • (X*Y-Y*X) := by
    rw [map_mul,map_mul,hX,hY,near_mul,near_mul,pow_one,pow_two,
      mul_smul,smul_sub,smul_sub,smul_add,smul_add,smul_add,smul_add]
    abel
  have hu : ρ (h*g) * ρ ((h*g)⁻¹) = 1 := by rw [←map_mul,mul_inv_cancel,map_one]
  refine ⟨(X*Y-Y*X)*ρ ((h*g)⁻¹),?_,?_⟩
  · rw [word,map_mul,←Matrix.smul_mul,←ht,Matrix.sub_mul,hu,add_sub_cancel]
  · rw [map_mul,hn.inv.red_eq (by decide),Matrix.mul_one,map_sub,map_mul,map_mul]

theorem layer_trace (h : Layer n A x) (hn : 0 < n) (hd : A.det=1) :
    x.trace=0 := by
  obtain ⟨X,rfl,rfl⟩ := h
  have ht (a : ℤ_[2]) : (1+a • X).det = 1+a*(X.trace+a*X.det) := by
    simp [Matrix.det_fin_two,Matrix.trace_fin_two];ring
  rw [ht,add_eq_left] at hd
  have hu := (mul_eq_zero.mp hd).resolve_left (pow_ne_zero n (by norm_num))
  have hr := congrArg PadicInt.toZMod hu
  rw [map_add,map_mul,map_pow,map_ofNat,show (2:ZMod 2)=0 by decide,
      zero_pow hn.ne',zero_mul,add_zero,map_zero] at hr
  simpa [red,RingHom.mapMatrix_apply,Matrix.trace_fin_two] using hr

theorem improve (ha : Layer n A x) (hg : Layer n (ρ g) x) :
    Near (n+1) (A*ρ g⁻¹) := by
  obtain ⟨X,hX,rfl⟩ := ha
  obtain ⟨Y,hY,he⟩ := hg
  obtain ⟨Z,hZ⟩ := red_div (show red (X-Y)=0 by rw [map_sub,he,sub_self])
  have ht : A - ρ g = (2:ℤ_[2])^(n+1) • Z := by
    rw [hX,hY,add_sub_add_left_eq_sub,←smul_sub,hZ,pow_succ,mul_smul]
  refine ⟨Z*ρ g⁻¹,?_⟩
  rw [←Matrix.smul_mul,←ht,Matrix.sub_mul,←map_mul,mul_inv_cancel,map_one,add_sub_cancel]

end DotsCurve.TateImage
#print axioms DotsCurve.TateImage.bracket
#print axioms DotsCurve.TateImage.improve
#print axioms DotsCurve.TateImage.layer_trace