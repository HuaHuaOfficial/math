import ReciprocalSums.DescentCohomology.CTNames
import ReciprocalSums.DescentCohomology.CTCargo
import ReciprocalSums.Descent.LocalAugment

/-!
# Reading the actual first nonzero Taylor coefficient at every large level

A drop of one derivative costs one address bit, not one precision digit.
All computations are on the original row. The equation exponent e+1
is held fixed throughout the drop.
-/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace ReciprocalSums.DescentCohomology.Bank.FiniteRow
open ReciprocalSums.EllipticCurves ReciprocalSums.DescentCohomology.Ink LocalTwo.Unram.Generator
open PowerSeries PowerSeries.WithPiTopology Filter
open scoped Classical Topology PowerSeries.WithPiTopology
local notation "O" => ℤ_[2]
local notation "k" => ℚ_[2]
local notation "R" => PadicInt.toZModPow (p:=2)
variable {h e b j n:ℕ} {c:Index h→O}

def Digits (e b j:ℕ) (c:Index h→O) : Prop :=
  (∀i<b,R (e+1) (coeff i (stamp c))=0) ∧ R j (coeff b (stamp c))≠0

theorem choose_exp (n a:ℕ) :
    coeff a ((1+X:Tape)^n)=(n.choose a:O):=by
  have he:(1+X:Tape)^n=(((1:Polynomial O)+Polynomial.X)^n).toPowerSeries:=by simp
  rw [he,Polynomial.coeff_coe,Polynomial.coeff_one_add_X_pow]

theorem binomial (c:Index h→O) (e:ℕ) {i:ℕ} (hi:i≤n) :
    read (n+1) (R e ∘ c) (n-i)=R e (coeff i (stamp c)):=by
  rw [read_at,ite_eq_left (by omega),show n+1-1-(n-i)=i by omega,stamp,map_sum,map_sum]
  refine Finset.sum_congr rfl fun a _=>?_
  rw [Function.comp_apply,coeff_C_mul,choose_exp,map_mul,map_natCast,nsmul_eq_mul,mul_comm]

theorem prefix_turn (c:Index h→O) (e:ℕ) (hc:R e (∑i,c i)=0) :
    diff (R e ∘ antiDiff c)=R e ∘ c:=by
  have hv:R e ∘ antiDiff c=antiDiff (R e ∘ c):=by
    funext i
    simp only [antiDiff,Function.comp_apply,map_neg,map_sum]
  rw [hv,prefix_eq]
  simpa only [map_sum,Function.comp_apply] using hc

theorem next_digit (c:Index h→O) (e i:ℕ) (hh:e+(i+2)≤h)
    (hc:R e (∑i,c i)=0) :
    R e (coeff i (stamp (antiDiff c)))=R e (coeff (i+1) (stamp c)):=by
  have hw (a:Index h) : (2:ℕ)^e • (R e ∘ antiDiff c) a=0:=by
    rw [nsmul_eq_mul,ZMod.natCast_self,zero_mul]
  have hr:=read_diff (n:=i+1) hh hw
  rw [prefix_turn c e hc] at hr
  rw [←binomial _ e (le_refl i),←binomial _ e (le_refl (i+1)),hr,
      Nat.sub_self,Nat.sub_self]

theorem Digits.total (hd:Digits e (b+1) j c) : R (e+1) (∑i,c i)=0:=by
  have hu:=hd.1 0 (Nat.succ_pos _)
  rwa [coeff_zero_eq_constantCoeff,stamp_aug] at hu

theorem Digits.next (hd:Digits e (b+1) j c) (hh:e+1+(b+2)≤h) (hj:j≤e+1) :
    Digits e b j (antiDiff c):=by
  have hz:R j (∑i,c i)=0:=(no_read _ _).mpr ((pow_dvd_pow (2:O) hj).trans
    ((no_read _ _).mp hd.total))
  constructor
  · intro i hi
    rw [next_digit _ _ _ (by omega) hd.total]
    exact hd.1 _ (by omega)
  rw [next_digit _ _ _ (by omega) hz]
  exact hd.2

theorem small_iff (e:ℕ) (x:O) :
    R e x=0 ↔ ‖(x:k)‖≤(1/2:ℝ)^e:=by
  change R e x=0 ↔ ‖x‖≤(1/2:ℝ)^e
  rw [show (1/2:ℝ)^e=((2:ℕ):ℝ)^(-(e:ℤ)) by simp [zpow_neg],
    PadicInt.norm_le_pow_iff_mem_span_pow,←PadicInt.ker_toZModPow,RingHom.mem_ker]

theorem Digits.low (hd:Digits e 0 j c) :
    (1/2:ℝ)^j≤‖∑i,(c i:k)‖:=by
  have hv:=hd.2
  rw [coeff_zero_eq_constantCoeff,stamp_aug] at hv
  have hq:=(not_le.mp ((small_iff j (∑i,c i)).not.mp hv)).le
  rwa [PadicInt.coe_sum] at hq

variable {V:Ultrafilter ℕ} {height:ℕ→ℕ} {C₀:∀i,Index (height i)→O} {f:Tape}

theorem stamp_entries (hc:Tendsto (fun i=>stamp (C₀ i)) V (𝓝 f)) (a e:ℕ) :
    ∀ᶠ i in V,R e (coeff a (stamp (C₀ i)))=R e (coeff a f):=by
  have ht:Tendsto (fun i=>coeff a (stamp (C₀ i))) V (𝓝 (coeff a f)):=
    ((continuous_coeff O a).tendsto f).comp hc
  filter_upwards [ht.eventually (Metric.ball_mem_nhds _
    (by positivity : 0<((2:ℕ):ℝ)^(-(e:ℤ))))] with i hi
  have he:=hi.le
  rw [dist_eq_norm,PadicInt.norm_le_pow_iff_mem_span_pow,←PadicInt.ker_toZModPow,
     RingHom.mem_ker,map_sub,sub_eq_zero] at he
  exact he

theorem leading_digits (hc:Tendsto (fun i=>stamp (C₀ i)) V (𝓝 f))
    (ho:order (up f)=↑b) :
    ∃j:ℕ,∀e:ℕ,∀ᶠ i in V,Digits e b j (C₀ i):=by
  obtain ⟨hi,hz⟩:=order_eq_nat.mp ho
  have hne:coeff b f≠0:=by
    intro h
    exact hi (by rw [up,coeff_map,h,map_zero])
  obtain ⟨j,hj⟩:∃j:ℕ,R j (coeff b f)≠0:=by
    by_contra! h
    exact hne (PadicInt.ext_of_toZModPow.mp fun n=>by rw [h,map_zero])
  refine ⟨j,fun e=>?_⟩
  filter_upwards [stamp_entries hc b j,eventually_all.mpr (fun i:Fin b=>
    stamp_entries hc i.val (e+1))] with i h₀ hs
  refine ⟨fun a ha=>?_,by rwa [h₀]⟩
  have h:coeff a f=0:=by
    apply (IsFractionRing.injective O k)
    rw [map_zero,←coeff_map]
    exact hz _ ha
  rw [show R (e+1) (coeff a (stamp (C₀ i)))=R (e+1) (coeff a f) from hs ⟨a,ha⟩,
      h,map_zero]

end ReciprocalSums.DescentCohomology.Bank.FiniteRow
end
