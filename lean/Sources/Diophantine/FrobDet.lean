import DotsFrobIdeal

/-! Red69. The signed Frobenius chord as a section on the affine chart.
The product with its conjugate is a polynomial of degree exactly 3p+2.
A collision with the Frobenius row gives multiplicity at least p, even
at ramified points. No hypothesis on separability appears here. -/
set_option autoImplicit false
set_option maxHeartbeats 700000
noncomputable section
namespace DotsCurve.FrobProof
open DotsBTrace WeierstrassCurve Affine Polynomial Finset
open scoped Classical
variable {k : Type} [Field k] {m : k}

def detAt {R : Type*} [CommRing R] (p : ℕ) (a b x y : R) : R :=
  (y^p+b)*(x-a) + (x^p-a)*(y-b)

def detSection (m : k) (p : ℕ) (a b : k) : (E m).CoordinateRing :=
  detAt p (constC m a) (constC m b) (ringMap m X) (ordinate m)

def evenX (p : ℕ) (b : k) : k[X] := C b * (X-X^p)
def oddX (p : ℕ) (m a : k) : k[X] := (X-C a)*(cubic m)^(p/2)+(X^p-C a)
def normX (p : ℕ) (m a b : k) : k[X] :=
  cubic m * (oddX p m a)^2 - (evenX p b)^2

variable {p : ℕ} {a b : k}

theorem normX_degree (hp : Odd p) (hp' : 2<p) (m a b : k) :
    (normX p m a b).natDegree = 3*p+2 := by
  have h₁ : ((X-C a)*(cubic m)^(p/2)).natDegree = 1+(p/2)*3 := by
    rw [natDegree_mul (X_sub_C_ne_zero _) (pow_ne_zero _ (cubic_ne _)),
      natDegree_X_sub_C,natDegree_pow,cubic_deg]
  have h₂ : ((X^p : k[X])-C a).natDegree ≤ p := by
    refine (natDegree_sub_le ..).trans ?_
    rw [natDegree_pow,natDegree_X,natDegree_C];simp
  have h₃ : (evenX p b).natDegree ≤ p := by
    refine (natDegree_mul_le (p:=C b) (q:=X-X^p)).trans ?_
    rw [natDegree_C,zero_add]
    refine (natDegree_sub_le ..).trans ?_
    rw [natDegree_pow,natDegree_X];omega
  have hodd : p=2*(p/2)+1 := by obtain ⟨i,rfl⟩ := hp;omega
  have h₄ : (oddX p m a).natDegree = 1+(p/2)*3 := by
    have hx : ((X^p : k[X])-C a).natDegree < ((X-C a)*(cubic m)^(p/2)).natDegree := by omega
    rw [oddX,natDegree_add_eq_left_of_natDegree_lt hx,h₁]
  have hn : oddX p m a ≠ 0 := ne_zero_of_natDegree_gt (n:=0) (by omega)
  have hd : (cubic m * (oddX p m a)^2).natDegree = 3*p+2 := by
    rw [natDegree_mul (cubic_ne _) (pow_ne_zero _ hn),natDegree_pow,cubic_deg,h₄]
    omega
  have he : ((evenX p b)^2).natDegree < (cubic m * (oddX p m a)^2).natDegree := by
    rw [hd,natDegree_pow];omega
  exact (natDegree_sub_eq_left_of_natDegree_lt he).trans hd

theorem section_expansion (hp : Odd p) (m a b : k) :
    detSection m p a b =
      ringMap m (evenX p b) + ringMap m (oddX p m a) * ordinate m := by
  have hy : (ordinate m)^p = ringMap m ((cubic m)^(p/2)) * ordinate m := by
    rw [map_pow,←ordinate_sq,←pow_mul,←pow_succ,
      show 2*(p/2)+1=p by obtain ⟨n,rfl⟩ := hp;omega]
  simp only [detSection,detAt,evenX,oddX,hy,constC,RingHom.comp_apply,
    map_add,map_sub,map_mul,map_pow]
  ring

theorem section_norm (hp : Odd p) (m a b : k) :
    detSection m p a (-b) * detSection m p a b = ringMap m (normX p m a b) := by
  have hn : evenX p (-b) = -evenX p b := by rw [evenX,evenX,map_neg,neg_mul]
  rw [section_expansion hp,section_expansion hp,hn,map_neg,normX,map_sub,map_mul,
    map_pow,map_pow,←ordinate_sq]
  ring

theorem section_mem {P : Points m} (h : detAt p a b (xx P) (yy P) = 0) :
    detSection m p a b ∈ localI P := by
  let π := Ideal.Quotient.mk (localI P)
  have hx : π (ringMap m X) = π (constC m (xx P)) := by
    rw [←sub_eq_zero,←map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (local_mem P).1
  have hy : π (ordinate m) = π (constC m (yy P)) := by
    rw [←sub_eq_zero,←map_sub]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr (local_mem P).2
  apply Ideal.Quotient.eq_zero_iff_mem.mp
  change π (detSection m p a b) = 0
  have hv := congrArg (π.comp (constC m)) h
  simp only [RingHom.comp_apply,detAt,map_add,map_mul,map_sub,map_pow,map_zero] at hv
  simp only [detSection,detAt,map_add,map_mul,map_sub,map_pow,hx,hy]
  exact hv

theorem section_high [Fact p.Prime] [CharP k p] {P : Points m}
    (hx : (xx P)^p=a) (hy : (yy P)^p= -b) :
    detSection m p a b ∈ localI P ^ p := by
  let : CharP (E m).CoordinateRing p := charP_of_injective_ringHom (constC m).injective p
  have hu := Ideal.pow_mem_pow (local_mem P).1 p
  have hv := Ideal.pow_mem_pow (local_mem P).2 p
  have ep (x y : (E m).CoordinateRing) : (x-y)^p=x^p-y^p :=
    map_sub (frobenius _ p) x y
  rw [ep,←map_pow (constC m),hx] at hu
  rw [ep,←map_pow (constC m),hy,map_neg,sub_neg_eq_add] at hv
  exact (localI P ^ p).add_mem (Ideal.mul_mem_right _ _ hv) (Ideal.mul_mem_right _ _ hu)

/-- Collinearity on the actual Mathlib point group, including repeated
abscissae; only the identity is excluded. -/
private theorem chord {U V W : Points m} (hu : U ≠ 0) (hv : V ≠ 0) (hw : W ≠ 0)
    (h : U + V = -W) :
    (yy W-yy V)*(xx U-xx W)+(xx V-xx W)*(yy U-yy W)=0 := by
  rcases U with _|⟨x,y,h₁⟩
  · exact (hu rfl).elim
  rcases V with _|⟨u,v,h₂⟩
  · exact (hv rfl).elim
  by_cases he : x=u
  · rcases (Point.X_eq_iff (h₁:=h₁) (h₂:=h₂)).mp he with e | e
    · rw [e]
      ring
    · rw [e,neg_add_cancel] at h
      exact (hw (neg_eq_zero.mp h.symm)).elim
  rw [Point.add_of_X_ne' he,neg_inj] at h
  subst W
  simp only [xx,yy,Affine.negAddY,Affine.slope_of_X_ne he]
  field_simp
  ring

variable [Fact p.Prime] [CharP k p] {u : ZMod p}
open DotsCurve.Inert

theorem meets {P Z : Fiber k u} (hp : P ≠ 0) (hz : Z ≠ 0)
    (h : Z = P ∨ frob k u Z = -Z ∨ frob k u Z - Z = P) :
    detAt p (xx P) (yy P) (xx Z) (yy Z) = 0 := by
  have hx : xx (frob k u Z)=(xx Z)^p := by
    cases Z with
    | zero => exact (hz rfl).elim
    | some => rfl
  have hy : yy (frob k u Z)=(yy Z)^p := by
    cases Z with
    | zero => exact (hz rfl).elim
    | some => rfl
  rcases h with rfl|h|h
  · simp [detAt]
  · rw [detAt,←hx,←hy,h,xx_neg,yy_neg]
    ring
  have hn : frob k u Z ≠ 0 := by
    intro he
    apply hz
    exact AstraSelmer.onPoints_injective (frobenius k p) (from_base k u)
      (he.trans (map_zero (frob k u)).symm)
  have hc := chord hz (neg_ne_zero.mpr hn) hp (by rw [←h,neg_sub,sub_eq_add_neg])
  rw [xx_neg,yy_neg,hx,hy] at hc
  unfold detAt
  linear_combination hc

end DotsCurve.FrobProof
#print axioms DotsCurve.FrobProof.normX_degree
#print axioms DotsCurve.FrobProof.section_norm
#print axioms DotsCurve.FrobProof.section_high
#print axioms DotsCurve.FrobProof.meets