import C5.GlobalBound
namespace C5Certificate

private theorem zero_slope (c:ℝ) (h:∀ t:ℝ, -1 ≤ t → t ≤ 1 → 0 ≤ t^2+c*t) : c=0 := by
  rcases lt_trichotomy c 0 with hc|hc|hc
  · let u : ℝ := min 1 (-c/2)
    have h1 : u ≤ 1 := min_le_left _ _
    have h2 : u ≤ -c/2 := min_le_right _ _
    have hp : 0<u := lt_min (by norm_num) (by linarith only [hc])
    have hi := mul_pos hp (show 0 < -c-u by linarith only [hc,h2])
    have bad := h u (by linarith only [hp]) h1
    nlinarith only [bad,hi]
  · exact hc
  · let u : ℝ := min 1 (c/2)
    have h1 : u≤1 := min_le_left _ _
    have h2 : u≤c/2 := min_le_right _ _
    have hp : 0<u := lt_min (by norm_num) (by linarith only [hc])
    have hi := mul_pos hp (show 0<c-u by linarith only [hc,h2])
    have bad := h (-u) (by linarith only [h1]) (by linarith only [hp])
    nlinarith only [bad,hi]

private theorem grouped_unique (p q r:ℝ) (obj : 3*p+q+r=(49:ℝ)/12)
 (cp : ∀ a b c:ℝ, 0≤a → 0≤b → 0≤c →
    4*(a*b*p+a*c*q+b*c*r) ≤ (a+b+c)^2) :
 p=(35:ℝ)/36 ∧ q=(7:ℝ)/12 ∧ r=(7:ℝ)/12 := by
  have a : 28-24*p-8*q=0 := by
    apply zero_slope
    intro t h _
    have b := cp (6+t) 6 2 (by linarith only [h]) (by norm_num) (by norm_num)
    nlinarith only [b,obj]
  have b : 28-24*p-8*r=0 := by
    apply zero_slope
    intro t h _
    have b := cp 6 (6+t) 2 (by norm_num) (by linarith only [h]) (by norm_num)
    nlinarith only [b,obj]
  have c : 28-24*q-24*r=0 := by
    apply zero_slope
    intro t h _
    have b := cp 6 6 (2+t) (by norm_num) (by norm_num) (by linarith only [h])
    nlinarith only [b,obj]
  exact ⟨by linarith only [a,b,c],by linarith only [a,b,c],by linarith only [a,b,c]⟩

noncomputable def extremal : Fin 10→ℝ
 | 0 => (7:ℝ)/12
 | 1 => (7:ℝ)/12
 | 2 => (7:ℝ)/12
 | 3 => (7:ℝ)/12
 | 4 => 0
 | 5 => (35:ℝ)/36
 | 6 => (35:ℝ)/36
 | 7 => (35:ℝ)/36
 | 8 => (35:ℝ)/36
 | 9 => 0
theorem extremal_feasible : MetricRows extremal := by
  constructor
  · intro i
    fin_cases i <;> norm_num [extremal]
  all_goals try (norm_num [extremal] <;> done)
  intro a0 a1 a2 a3 a4 _ _ _ _ _
  simp only [extremal]
  have p := sq_nonneg (a0-((a1+a2)+(a3+a4))/6)
  have q := mul_nonneg (show (0:ℝ)≤35/36 by norm_num) (sq_nonneg ((a1+a2)-(a3+a4)))
  nlinarith only [p,q]
theorem extremal_objective : objective extremal = (49:ℝ)/12 := by
  norm_num [objective,extremal]
private theorem shape (d:Fin 10→ℝ) (h:MetricRows d)
 (obj:objective d=(49:ℝ)/12) (s:d 4=0) (t:d 9=0) : d=extremal := by
  have e1 : d 1=d 0 := by linarith only [h.tri012,h.tri021,s]
  have e3 : d 3=d 2 := by linarith only [h.tri034,h.tri043,t]
  have e6 : d 6=d 5 := by linarith only [h.tri134,h.tri143,t]
  have e7 : d 7=d 5 := by linarith only [h.tri123,h.tri213,s]
  have e8 : d 8=d 7 := by linarith only [h.tri234,h.tri243,t]
  have grp_obj : 3*d 5+d 0+d 2=(49:ℝ)/12 := by
    unfold objective at obj
    linarith only [e1,e3,e6,e7,e8,obj]
  have grp_cp : ∀ a b c:ℝ, 0≤a → 0≤b → 0≤c →
      4*(a*b*d 5+a*c*d 0+b*c*d 2) ≤ (a+b+c)^2 := by
    intro a b c ha hb hc
    have hv := h.cp c a 0 b 0 hc ha (le_refl 0) hb (le_refl 0)
    nlinarith only [hv]
  obtain ⟨p,q,r⟩ := grouped_unique (d 5) (d 0) (d 2) grp_obj grp_cp
  funext i
  fin_cases i <;> simp [extremal] <;> linarith only [e1,e3,e6,e7,e8,p,q,r,s,t]
theorem classify (d:Fin 10→ℝ) (h:MetricRows d) (obj:objective d=(49:ℝ)/12) :
 ∃ e, Dihedral d e ∧ Dihedral e extremal := by
  obtain ⟨e,f,de,ef,mf,ff,s,t⟩ := collapse_at_equality d h obj
  rw [shape f mf ff s t] at ef
  exact ⟨e,de,ef⟩
theorem five_point_metric :
 (∀ d:Fin 10→ℝ, MetricRows d → objective d ≤ (49:ℝ)/12) ∧
 (∃ d:Fin 10→ℝ, MetricRows d ∧ objective d=(49:ℝ)/12) ∧
 (∀ d:Fin 10→ℝ, MetricRows d → objective d=(49:ℝ)/12 →
   ∃ e, Dihedral d e ∧ Dihedral e extremal) :=
 ⟨objective_le,⟨extremal,extremal_feasible,extremal_objective⟩,classify⟩
#print axioms five_point_metric
end C5Certificate

