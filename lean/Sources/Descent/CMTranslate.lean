import ReceiverCMWeighted

/-! Actual inverse ideal translations, including their Euler polynomials.
The list ordering is arbitrary and no commutation assumption is needed. -/
noncomputable section
namespace DotsCurve.Center.Receiver.CM.Tate
open scoped Classical
open _root_.DotsCurve.Center.Receiver.CM.Dyadic

variable {A : Type} [CommRing A] [IsDedekindDomain A]
variable {n p N q : ℕ} {K : Type*} [Field K]
variable (θ : AddChar (ZMod (2^n)) K)
variable (a : ClassGroup A → ℤ_[2])

def pull (σ : Disk A n ≃ Disk A n) (G : Disk A n → K) : Disk A n → K :=
  G ∘ σ.symm

def step (σ : Disk A n ≃ Disk A n) (u v : K) (G : Disk A n → K) : Disk A n → K :=
  fun x => G x - u * pull σ G x + v * pull σ (pull σ G) x

def sieve (σ : ℕ → Disk A n ≃ Disk A n) (u v : ℕ → K) (G : Disk A n → K)
    (rs : List ℕ) : Disk A n → K :=
  rs.foldr (fun r H => step (σ r) (u r) (v r) H) G

def factor (t u v : K) : K := 1-u*t+v*t^2

variable [Fintype (ClassGroup A)]

theorem move {σ : Disk A n ≃ Disk A n} {b : ℤ_[2]}
    (hσ : ∀ d, coord a (σ d) = coord a d + red n b)
    (G : Disk A n → K) :
    trSum θ a (pull σ G) = θ (red n b) * trSum θ a G := by
  unfold trSum pull
  rw [← Equiv.sum_comp σ,Finset.mul_sum]
  refine Finset.sum_congr rfl (fun d _ => ?_)
  rw [Function.comp_apply,Equiv.symm_apply_apply,hσ,AddChar.map_add_eq_mul]
  ring

theorem once {σ : Disk A n ≃ Disk A n} {b : ℤ_[2]}
    (hσ : ∀ d, coord a (σ d) = coord a d + red n b)
    (G : Disk A n → K) (u v : K) :
    trSum θ a (step σ u v G) = factor (θ (red n b)) u v * trSum θ a G := by
  have e : trSum θ a (step σ u v G) = trSum θ a G - u * trSum θ a (pull σ G)
      + v * trSum θ a (pull σ (pull σ G)) := by
    unfold trSum step
    simp_rw [mul_add,mul_sub,Finset.sum_add_distrib,Finset.sum_sub_distrib,Finset.mul_sum]
    simp only [mul_left_comm u,mul_left_comm v]
  rw [e,move θ a hσ (pull σ G),move θ a hσ G,factor]
  ring

theorem all_steps {σ : ℕ → Disk A n ≃ Disk A n} {b : ℕ → ℤ_[2]}
    (G : Disk A n → K) (u v : ℕ → K) (rs : List ℕ)
    (hσ : ∀ r ∈ rs, ∀ d, coord a (σ r d) = coord a d + red n (b r)) :
    trSum θ a (sieve σ u v G rs) =
      (rs.map (fun r => factor (θ (red n (b r))) (u r) (v r))).prod * trSum θ a G := by
  induction rs with
  | nil => simp [sieve]
  | cons r rs ih =>
    rw [List.map_cons,List.prod_cons,mul_assoc,← ih (fun x hx => hσ x (List.mem_cons_of_mem _ hx))]
    exact once θ a (hσ r List.mem_cons_self) _ _ _

end DotsCurve.Center.Receiver.CM.Tate
#print axioms DotsCurve.Center.Receiver.CM.Tate.move
#print axioms DotsCurve.Center.Receiver.CM.Tate.all_steps