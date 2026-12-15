module rggen_interrupt #(
  parameter int             WIDTH       = 32,
  parameter bit [WIDTH-1:0] SOURCE_BITS = '1
)(
  input   logic             i_clk,
  input   logic             i_rst_n,
  input   logic [WIDTH-1:0] i_source,
  output  logic             o_irq
);
  logic irq;

  always_comb begin
    o_irq = irq;
  end

  always_ff @(posedge i_clk, negedge i_rst_n) begin
    if (!i_rst_n) begin
      irq <= 1'b0;
    end
    else begin
      irq <= |(i_source & SOURCE_BITS);
    end
  end
endmodule
