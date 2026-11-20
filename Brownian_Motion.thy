theory Brownian_Motion
  imports Gaussian_Process
begin

section \<open>Brownian motion\<close>

text \<open>Next: prove the fourth-moment bound for the Gaussian process:
  E[|B(t) - B(s)|^4] = 3 * |t - s|^2 for s,t \<ge> 0.
  Apply Kolmogorov_Chentsov with a = 4, b = 1, C = 3 and 0 < gamma < 1/4.
  Its conclusion gives a modification with locally Holder-continuous paths.
  Then transfer increment laws, independent increments, and B(0) = 0 to the
  modification. See modification_indep_increments in Stochastic_Processes.\<close>

end
